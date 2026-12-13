import Langlands.Representation.IsotypicRestriction
import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftCentreObstructionStatement
import Langlands.Global.AdelicTemperedWeightedAction
import Langlands.Representation.Unitary.IrreducibleIntertwining
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands (HasCharacterValue)
attribute [local instance] Langlands.trivialCoefficientAction

/-- The distribution of a smooth character twist agrees with the original
one on tests supported in the kernel of the character. -/
private theorem twist_value_on_kernel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G)) (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (htw : IsAdmissible (twist χ ρ)) {g : G} (hg : χ g = 1)
    {c : ℂ} (h : HasCharacterValue ρ hρ g c) : HasCharacterValue (twist χ ρ) htw g c := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have hloc : IsLocallyConstant fun x : G => (χ x : ℂ) :=
    (isLocallyConstant_of_isOpen_character_ker χ hχ).comp Units.val
  intro μ _
  obtain ⟨U, hU, hgU, hf⟩ := h μ
  refine ⟨U ∩ χ.ker, hU.inter hχ, ⟨hgU, hg⟩, fun f hsupp => ?_⟩
  have hw : Character.weightedTest χ hloc f = f := by
    apply Subtype.ext
    funext x
    change (χ x : ℂ) * f x = f x
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have hxk : χ x = 1 := (hsupp hx).2
      rw [hxk, Units.val_one, one_mul]
  rw [Character.distribution_twist_weightedTest μ ρ hρ χ hloc htw f, hw]
  exact hf f (hsupp.trans Set.inter_subset_left)

/-- Twists pulled back from characters of exponent dividing `n` preserve the
character relation because the corrected star map projects to the `n`-th power. -/
theorem IsKPCharacterLift.twist_of_pow_eq_one
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} {hn : (n : F) ≠ 0}
    {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {πt : Representation ℂ (K.pointwiseMul (determinantTwist H c)).Extension V}
    {π : Representation ℂ (GeneralLinear r F) W}
    (h : IsKPCharacterLift hn K H c D ε πt π) (χ : GeneralLinear r F →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set (GeneralLinear r F))) (hnχ : ∀ g, χ g ^ n = 1) :
    IsKPCharacterLift hn K H c D ε
      (twist (χ.comp (projection (K.pointwiseMul (determinantTwist H c)))) πt) π := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let χ₀ := χ.comp (projection (K.pointwiseMul (determinantTwist H c)))
  have h₀ : IsOpen (χ₀.ker : Set (K.pointwiseMul (determinantTwist H c)).Extension) :=
    hχ.preimage D.continuous_projection
  obtain ⟨hi, hg, hj, ha, hb, hv⟩ := h
  have ht := (isAdmissible_twist_iff χ₀ πt h₀).mpr ha
  refine ⟨(isIrreducible_twist_iff χ₀ πt).mpr hi, ?_, hj, ht, hb, fun x hx => ?_⟩
  · intro a v
    change (χ₀ (inl _ a) : ℂ) • πt (inl _ a) v = _
    simp only [χ₀, MonoidHom.comp_apply, NormalizedTwoCocycle.Extension.projection_inl,
      map_one, Units.val_one, one_smul, hg]
  · obtain ⟨a, b, hval, hbs, he⟩ := hv x hx
    refine ⟨a, b, twist_value_on_kernel χ₀ h₀ πt ha ht ?_ hval, hbs, he⟩
    simp only [χ₀, MonoidHom.comp_apply, projection_kpTwistedStarMap, map_pow, hnχ]

open Filter MeasureTheory Langlands.Global Langlands.Analysis

section Hilbert

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {R : Representation ℂ G E} {V : Submodule ℂ E}
  (χ : G →* ℂˣ) (U : E →ₗᵢ[ℂ] E) (hU : ∀ g x, R g (U x) = (χ g : ℂ) • U (R g x))

include hU in
private theorem irreducible_map (hV : IsIrreducibleSubrepresentation R V) :
    IsIrreducibleSubrepresentation R (V.map U.toLinearMap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Submodule.map_coe]
    exact U.isometry.isClosedEmbedding.isClosedMap _ hV.1
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV.2.1
    intro h
    have hmem : U x ∈ V.map U.toLinearMap := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hx0 (U.injective (hmem.trans U.map_zero.symm))
  · rintro g _ ⟨x, hx, rfl⟩
    change R g (U x) ∈ _
    rw [hU]
    exact Submodule.smul_mem _ _ ⟨_, hV.2.2.1 g x hx, rfl⟩
  · intro W hW hclosed hinv
    have le : W.comap U.toLinearMap ≤ V := by
      intro x hx
      obtain ⟨y, hy, he⟩ := hW hx
      exact U.injective he ▸ hy
    have inv : ∀ g, ∀ x ∈ W.comap U.toLinearMap, R g x ∈ W.comap U.toLinearMap := by
      intro g x hx
      have hm := hinv g (U x) hx
      rw [hU] at hm
      change U (R g x) ∈ W
      simpa only [← mul_smul, inv_mul_cancel₀ (χ g).ne_zero, one_smul] using
        W.smul_mem (χ g : ℂ)⁻¹ hm
    have eq : (W.comap U.toLinearMap).map U.toLinearMap = W := by
      apply le_antisymm (Submodule.map_le_iff_le_comap.mpr le_rfl)
      intro x hx
      obtain ⟨y, _, rfl⟩ := hW hx
      exact ⟨y, hx, rfl⟩
    rcases hV.2.2.2 _ le (hclosed.preimage U.continuous) inv with h | h
    · left
      rw [← eq, h, Submodule.map_bot]
    · right
      rw [← eq, h]

include hU in
private theorem map_ne_of_central (hV : IsIrreducibleSubrepresentation R V)
    (hR : ∀ g x, ‖R g x‖ = ‖x‖) {z : G} (hz : z ∈ Subgroup.center G) (hne : χ z ≠ 1) :
    V.map U.toLinearMap ≠ V := by
  have : CompleteSpace V := hV.1.completeSpace_coe
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV.2.1
  obtain ⟨A, hA⟩ : ∃ A : G →* (V →L[ℂ] V), ∀ g (x : V), (A g x : E) = R g x :=
    ⟨{ toFun := fun g => ((isometricOperator R hR g).comp V.subtypeL).codRestrict V
          fun x => hV.2.2.1 g x x.2
       map_one' := ContinuousLinearMap.ext fun x => Subtype.ext (by
          change R 1 x = x
          rw [map_one]
          rfl)
       map_mul' := fun a b => ContinuousLinearMap.ext fun x => Subtype.ext (by
          change R (a * b) x = R a (R b x)
          rw [map_mul]
          rfl) }, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ := Langlands.Archimedean.exists_eq_scalar_of_unitary_commute A
    (fun g v w => by
      rw [Submodule.coe_inner, Submodule.coe_inner, hA, hA]
      exact (⟨R g, hR g⟩ : E →ₗᵢ[ℂ] E).inner_map_map v w)
    ⟨inferInstance, eq_bot_or_eq_top_of_isIrreducibleSubrepresentation R hV A hA⟩
    (A z) (fun g => by
      show A z * A g = A g * A z
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hz g)])
  have scal (x : E) (hx : x ∈ V) : R z x = c • x := by
    simpa only [hc, smul_apply, ContinuousLinearMap.id_apply,
      Submodule.coe_smul_of_tower] using (hA z ⟨x, hx⟩).symm
  intro heq
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV.2.1
  have hu : U x ∈ V := heq ▸ (show U x ∈ V.map U.toLinearMap from ⟨x, hx, rfl⟩)
  have he : (χ z : ℂ) • U (R z x) = (1 : ℂ) • U (R z x) := by
    rw [← hU, one_smul, scal _ hu, scal x hx, map_smul]
  have hn : U (R z x) ≠ 0 := by
    rw [← norm_ne_zero_iff, U.norm_map, hR]
    exact norm_ne_zero_iff.mpr hx0
  exact hne (Units.ext (smul_left_injective ℂ hn he))

end Hilbert

section Adelic

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
  (χ : D.cocycle.Extension →* ℂˣ)

private theorem exists_multiplication_isometry
    (hc : @Continuous _ _ D.adelicTopology _ χ)
    (hn : ∀ g, ‖(χ g : ℂ)‖ = 1) (hk : kpAutomorphicSubgroup D σ ≤ χ.ker) :
    ∃ U : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν,
      ∀ g x, kpL2RightAction ν hν g (U x) = (χ g : ℂ) • U (kpL2RightAction ν hν g x) := by
  let _ := D.adelicTopology
  have : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  let Γ := kpAutomorphicSubgroup D σ
  have hinv (γ : Γ) (x : D.cocycle.Extension) : (χ (γ.val * x) : ℂ) = χ x := by
    have hγ : χ γ.val = 1 := hk γ.property
    rw [map_mul, hγ, one_mul]
  let a := LeftCosetSpace.lift Γ (fun x => (χ x : ℂ)) hinv
  have hm : AEStronglyMeasurable a ν :=
    (LeftCosetSpace.continuous_lift Γ _ hinv (Units.continuous_val.comp hc)).aestronglyMeasurable
  have ha (q : KPAutomorphicQuotient D σ) : ‖a q‖ = 1 := by
    induction q using Quotient.inductionOn with
    | _ x => exact hn x
  have hb (q) := (ha q).le
  let M := l2Multiplication ν a hm 1 hb
  have hM (x : Lp ℂ 2 ν) : (M x : KPAutomorphicQuotient D σ → ℂ) =ᵐ[ν] fun q => a q * x q :=
    coeFn_l2Multiplication ν a hm 1 hb x
  have normM (x : Lp ℂ 2 ν) : ‖M x‖ = ‖x‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hM x] with q hq
    rw [hq, norm_mul, ha, one_mul]
  refine ⟨⟨M.toLinearMap, normM⟩, fun g x => ?_⟩
  have he (q : KPAutomorphicQuotient D σ) :
      a (LeftCosetSpace.rightTranslate Γ g q) = (χ g : ℂ) * a q := by
    induction q using Quotient.inductionOn with
    | _ y =>
      change (χ (y * g) : ℂ) = (χ g : ℂ) * (χ y : ℂ)
      rw [map_mul, Units.val_mul, mul_comm]
  let R := Lp.compMeasurePreserving (LeftCosetSpace.rightTranslate Γ g) (hν g) (E := ℂ) (p := 2)
  change R (M x) = (χ g : ℂ) • M (R x)
  apply Lp.ext
  have hR (f : Lp ℂ 2 ν) : (R f : KPAutomorphicQuotient D σ → ℂ) =ᵐ[ν]
      f ∘ LeftCosetSpace.rightTranslate Γ g := Lp.coeFn_compMeasurePreserving f (hν g)
  filter_upwards [hR (M x), (hν g).quasiMeasurePreserving.ae_eq_comp (hM x),
    Lp.coeFn_smul (χ g : ℂ) (M (R x)), hM (R x), hR x] with q h1 h2 h3 h4 h5
  rw [h1, h2, Function.comp_apply, he, h3, Pi.smul_apply, h4, h5, Function.comp_apply,
    smul_eq_mul, mul_assoc]

variable (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν)
  (hU : ∀ g x, kpL2RightAction ν hν g (U x) = (χ g : ℂ) • U (kpL2RightAction ν hν g x))
  {V : Submodule ℂ (Lp ℂ 2 ν)}

include hU in
private theorem discrete_map {ε : A →* ℂˣ} (hk : ∀ a, χ (inl D.cocycle a) = 1)
    (hV : IsKPDiscreteAutomorphicRepresentation ν hν ε V) :
    IsKPDiscreteAutomorphicRepresentation ν hν ε (V.map U.toLinearMap) := by
  refine ⟨?_, irreducible_map χ U hU hV.2⟩
  rintro _ ⟨x, hx, rfl⟩ a
  change kpL2RightAction ν hν _ (U x) = _ • U x
  rw [hU, hk, Units.val_one, one_smul, hV.1 hx a, map_smul]

include hU in
private theorem isotypic_map {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G W} {j : G →* D.cocycle.Extension} {ξ : G →* ℂˣ}
    (hξ : ∀ g, ξ g = χ (j g)) (hV : IsKPL2RightTranslationIsotypic ν hν τ j V) :
    IsKPL2RightTranslationIsotypic ν hν (twist ξ τ) j (V.map U.toLinearMap) := by
  let Hom (π : Representation ℂ G W) (P : Submodule ℂ (Lp ℂ 2 ν)) : Set (W →ₗ[ℂ] Lp ℂ 2 ν) :=
    {T | (∀ x, T x ∈ P) ∧ ∀ g x, T (π g x) = kpL2RightAction ν hν (j g) (T x)}
  have trans (T) (hT : T ∈ Hom τ V) :
      U.toLinearMap.comp T ∈ Hom (twist ξ τ) (V.map U.toLinearMap) := by
    refine ⟨fun x => ⟨_, hT.1 x, rfl⟩, fun g x => ?_⟩
    change U (T ((ξ g : ℂ) • τ g x)) = kpL2RightAction ν hν (j g) (U (T x))
    rw [map_smul, map_smul, hξ, hT.2, hU]
  obtain ⟨⟨T, hT, hne⟩, hcl⟩ := hV
  refine ⟨⟨_, trans T hT, fun he => hne ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro x
    apply U.injective
    exact (LinearMap.congr_fun he x).trans U.map_zero.symm
  · refine (Submodule.map_mono hcl).trans ((Submodule.topologicalClosure_map
      U.toContinuousLinearMap _).trans (Submodule.topologicalClosure_mono ?_))
    rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun T => iSup_le fun ht => ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem (U.toLinearMap.comp T)
      (Submodule.mem_iSup_of_mem (trans T ht) ⟨x, rfl⟩)

end Adelic

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem equiv_of_isotypic {H G : Type*} [Group H] [Group G]
    {V W E : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E]
    (φ : H →* G) (hφ : Function.Surjective φ) (π : Representation ℂ H E)
    {τ : Representation ℂ G V} {σ : Representation ℂ G W}
    (ht : τ.IsIrreducible) (hs : σ.IsIrreducible)
    (h : CompactSplitting.isotypicPart (τ.comp φ) π = ⊤)
    (f : Representation.IntertwiningMap (σ.comp φ) π) (hf : f.toLinearMap ≠ 0) :
    Nonempty (τ.Equiv σ) := by
  have ht' := (Clifford.isIrreducible_comp_iff_of_surjective φ hφ τ).mpr ht
  have hs' := (Clifford.isIrreducible_comp_iff_of_surjective φ hφ σ).mpr hs
  have hi := (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right (fun he => hf (by rw [he]; rfl))
  have he := CompactSplitting.isotypicPart_comap_of_injective (τ.comp φ) (σ.comp φ) π f hi
  rw [h, Submodule.comap_top] at he
  have hex : ∃ t : Representation.IntertwiningMap (τ.comp φ) (σ.comp φ), t ≠ 0 := by
    by_contra! hzero
    have hb : (⊤ : Submodule ℂ W) ≤ ⊥ := by
      rw [he]
      apply iSup_le
      intro t
      rw [hzero t]
      exact le_of_eq (LinearMap.range_zero)
    apply hf
    ext x
    have hx : x = 0 := hb (show x ∈ (⊤ : Submodule ℂ W) from Submodule.mem_top)
    rw [hx, map_zero, map_zero]
  obtain ⟨t, ht0⟩ := hex
  let t' : τ.IntertwiningMap σ :=
    { toLinearMap := t.toLinearMap
      isIntertwining' := by
        intro g
        obtain ⟨a, rfl⟩ := hφ g
        exact t.isIntertwining' a }
  exact ⟨t'.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero t).resolve_right ht0)⟩

section Global
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup
  kpGlobalLiftSmoothGroup kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r' : ℕ} (c : ℤ)
  (hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r' + 1) (placeCompletion K w)))
  (ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r' + 1) (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r' + 1 + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r' + 1 + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : KTheory.NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ w, TopologicalSpace ((D₀).localCocycle w).Extension]
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
  [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  {σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension}
  (ν : Measure (KPAutomorphicQuotient D₀ σ)) (hν : IsKPQuotientRightInvariant D₀ σ ν)
  (S : CuspidalOperatorRealization K r')

set_option hygiene false in
local notation "Gv" => GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion

private theorem elliptic_of_lift {V : Submodule ℂ (Lp ℂ 2 ν)}
    (hV : IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V)
    {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ Gv W)
    (hπ : IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp π (Matrix.GeneralLinearGroup.map (e v).toRingHom)))
    (hi : π.IsIrreducible) (hq : JacquetLanglands.IsEssentiallySquareIntegrable π) :
    IsKPFinitePlaceEllipticComponent hζ v c hc ρ hJ s hs ε hε ν hν V := by
  obtain ⟨Wt, Y, _, _, _, _, τt, τ, hiso, hτ, hl⟩ := hV
  refine ⟨Wt, Y, _, _, _, _, τt, τ, hiso, hl, ?_⟩
  obtain ⟨Dv, _, hv⟩ := hl
  obtain ⟨f, hf⟩ := hπ.1
  have surj : Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin (r' + 1))
      (e v).toRingHom) := by
    intro g
    refine ⟨Matrix.GeneralLinearGroup.map (e v).symm.toRingHom g, ?_⟩
    ext i j
    exact (e v).apply_symm_apply (g i j)
  obtain ⟨E⟩ := equiv_of_isotypic _ surj _ hv.2.2.1 hi hτ.2 f hf
  exact (JacquetLanglands.isEssentiallySquareIntegrable_iff_of_equiv E).mpr hq

private theorem global_lift_map {V : Submodule ℂ (Lp ℂ 2 ν)}
    (χ : (D₀).cocycle.Extension →* ℂˣ) (U : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ν)
    (hU : ∀ g x, kpL2RightAction ν hν g (U x) = (χ g : ℂ) • U (kpL2RightAction ν hν g x))
    (ξ : Gv →* ℂˣ) (ho : IsOpen (ξ.ker : Set Gv)) (hn : ∀ g, ξ g ^ n = 1)
    (hξ : ∀ x, ξ (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ) x) =
      χ (kpFinitePlaceTwistedAdelicEmbedding hζ v c hc ρ hJ s hs x))
    (hV : IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S V) :
    IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S (V.map U.toLinearMap) := by
  obtain ⟨Wt, Y, _, _, _, _, τt, τ, hiso, hτ, Dv, hd, hl⟩ := hV
  let ξ₀ := ξ.comp (projection (kpFinitePlaceTwistedCocycle hζ v c hc ρ))
  exact ⟨Wt, Y, _, _, _, _, twist ξ₀ τt, τ, isotypic_map hν χ U hU hξ hiso, hτ,
    Dv, hd, hl.twist_of_pow_eq_one ξ ho hn⟩

end Global

/-- A twist undetected on star images excludes global uniqueness when it changes the
central action. -/
theorem kpGlobalLiftCentreObstruction : KPGlobalLiftCentreObstructionStatement := by
  intro K _ _ _ n _ hζ r' hr c hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc ε hε e he heK
    ν hν hnν hfν S hS hsph hmet u hu hsq
    D σ χ hcont hnorm hker hcoef hfin hz hglobal
  obtain ⟨V, hd, hl, huniq⟩ := hglobal K n hζ r' hr c hc ρ J hJ s hs hcoeff hTor hopen hloc
    ε hε e he heK ν hν hnν hfν S hS hsph hmet u hu hsq
  obtain ⟨U, hU⟩ := exists_multiplication_isometry hν χ hcont hnorm hker
  have hw (v) : IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S
      (V.map U.toLinearMap) := by
    obtain ⟨ξ, ho, hn, hξ⟩ := hfin v
    exact global_lift_map hζ v c hc ρ hJ s hs ε hε e ν hν S χ U hU ξ ho hn hξ (hl v)
  have hel (i) : IsKPFinitePlaceEllipticComponent hζ (u i) c hc ρ hJ s hs ε hε ν hν
      (V.map U.toLinearMap) := by
    obtain ⟨W, _, _, π, hπ, hi, hq, _⟩ := hsq i
    exact elliptic_of_lift hζ (u i) c hc ρ hJ s hs ε hε e ν hν S (hw (u i)) π hπ hi hq
  obtain ⟨z, hz, hne⟩ := hz
  exact map_ne_of_central χ U hU hd.2 (fun g => (kpL2RightTranslate ν hν g).norm_map) hz hne
    (huniq _ (discrete_map hν χ U hU hcoef hd) (Eventually.of_forall hw) (hel 0) (hel 1))

end Langlands.KazhdanPatterson
