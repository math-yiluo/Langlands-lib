import Langlands.Covering.KazhdanPatterson.KPSummandProductTraceStatement
import Langlands.Covering.KazhdanPatterson.KPFiniteProductTraceProof
import Langlands.Covering.KazhdanPatterson.KPOutsideLevelCompressionProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteArchimedeanFactorProof
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitSections
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Analysis _root_.Topology
open Langlands.TraceFormula.IsotypicTrace
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.InnerProductSpace Classical

attribute [local instance] trivialCoefficientAction

open Langlands.UnitaryOccurrence Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Analysis.OperatorIdeals

private theorem commutes_fixed_projection {G E : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (π : G →* (E →L[ℂ] E))
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (K : Subgroup G)
    (L : E →L[ℂ] E) (hL : ∀ g, Commute L (π g)) : Commute L (fixedSpace π K).starProjection := by
  refine commute_starProjection_of_invariant _ _ (fun x hx =>
    mem_fixedSpace_of_commute (fun g => (hL g).eq) hx) (fun x hx => mem_fixedSpace_of_commute ?_ hx)
  intro g
  have h := congrArg star (hL g⁻¹).eq
  rw [star_mul, star_mul, ContinuousLinearMap.star_eq_adjoint (π _), adjoint_eq_inv π hu, inv_inv] at h
  exact h.symm

private theorem separate_by_ranges {G F E V : Type} [Group G] [Group F] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [AddCommGroup V] [Module ℂ V] (π : G →* (E →L[ℂ] E))
    (ι : F →* G) (τ : Representation ℂ F V)
    (hd : let H : Set (V →ₗ[ℂ] E) := {T | ∀ g x, T (τ g x) = π (ι g) (T x)}
      (⨆ T ∈ H, LinearMap.range T).topologicalClosure = ⊤) : OccurrencesSeparate π ι τ := by
  intro B B' h
  have he : (⊤ : Submodule ℂ E) ≤ LinearMap.ker (B - B').toLinearMap := by
    rw [← hd]
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun T => iSup_le fun hT => ?_)
      (B - B').isClosed_ker
    rintro _ ⟨x, rfl⟩
    exact sub_eq_zero.mpr (h T hT x)
  ext1 x
  exact sub_eq_zero.mp (he (Submodule.mem_top (x := x)))

private theorem local_fixed_of_intertwiner {G E U : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [AddCommGroup U] [Module ℂ U] (π : G →* (E →L[ℂ] E))
    (τ : Representation ℂ G U) (hi : τ.IsIrreducible) (K : Subgroup G)
    (hne : fixedVectors τ K ≠ ⊥) (j : U →ₗ[ℂ] E) (hj : ∀ g x, j (τ g x) = π g (j x))
    (hj0 : j ≠ 0) : fixedSpace π K ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hinj := injective_of_isIrreducible π τ hi j hj hj0
  refine (Submodule.ne_bot_iff _).mpr ⟨j x, mem_fixedSpace.mpr ?_, fun h =>
    hx0 (hinj (h.trans (map_zero j).symm))⟩
  intro g hg
  rw [← hj]
  unfold fixedVectors at hx
  rw [Representation.mem_invariants] at hx
  exact congrArg j (hx ⟨g, hg⟩)

private theorem disjoint_single_commute {I : Type} [DecidableEq I] {G : I → Type} [∀ i, Group (G i)]
    (K : ∀ i, Subgroup (G i)) {i j : I} (h : i ≠ j) (x : G i) (y : G j) :
    Commute (RestrictedProduct.mulSingleMonoidHom K i x) (RestrictedProduct.mulSingleMonoidHom K j y) := by
  apply RestrictedProduct.ext
  intro k
  change RestrictedProduct.mulSingle K i x k * RestrictedProduct.mulSingle K j y k =
    RestrictedProduct.mulSingle K j y k * RestrictedProduct.mulSingle K i x k
  by_cases hk : k = i
  · subst k
    rw [RestrictedProduct.mulSingle_eq_of_ne K y h, mul_one, one_mul]
  · rw [RestrictedProduct.mulSingle_eq_of_ne K x hk, mul_one, one_mul]

-- Keep the functional calculus in the trace class predicate opaque to elaboration.
attribute [local irreducible] IsTraceClass leftModulus operatorTrace

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 4000000 in
/-- Factor the tested trace on a discrete summand by the spherical line
outside the test places and the commuting archimedean occurrence. -/
theorem kpSummandProductTraceData :
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ) [NeZero n] (A : Type) [CommGroup A]
    [Finite A] (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)
    (σ : RationalGL K r →* D.cocycle.Extension)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    r ≠ 0 → (∀ a : A, a ^ n = 1) →
    (∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ) →
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    ∀ (ν : Measure (KPAutomorphicQuotient D σ)) (hν : IsKPQuotientRightInvariant D σ ν)
      [IsFiniteMeasure ν] (X : Submodule ℂ (Lp ℂ 2 ν))
      (hX : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X),
    let R := restrictAction (kpL2RightOperator ν hν) X hX.2.2.1
    let B := D.coverMap.comp (D.restrictIn (kpArchimedeanPlaces K)ᶜ)
    let π := R.comp B
    let H := R.comp (kpPureArchimedeanSubgroup D).subtype
    letI : CompleteSpace X := hX.1.completeSpace_coe
    ∀ (W : Submodule ℂ X) (hW : IsIrreducibleInvariantSubspace H W),
    letI : CompleteSpace W := hW.2.1.completeSpace_coe
    (∃ T : Finset (KTheory.NumberFieldPlace K), ∀ b ∈ D.levelFamiliesAway T,
        ∀ x ∈ W, R (D.coverMap b) x = x) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (v : S ↪ KTheory.NumberFieldPlace K),
    (∀ p, v p ∉ kpArchimedeanPlaces K) →
    (∀ i ∉ Set.range v, i ∉ kpArchimedeanPlaces K →
      IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
      IsCompact (D.liftedLevel i : Set (D.localCocycle i).Extension) ∧
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
        (τ : Representation ℂ (D.localCocycle i).Extension U),
        IsAdmissible τ ∧ τ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν τ (D.localEmbedding i) X ∧
        fixedVectors τ (D.liftedLevel i) ≠ ⊥ ∧ Module.finrank ℂ (fixedVectors τ (D.liftedLevel i)) ≤ 1) →
    ∀ (G : S → Type) [∀ p, Group (G p)] [∀ p, TopologicalSpace (G p)]
      [∀ p, IsTopologicalGroup (G p)] [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
      [∀ p, TotallyDisconnectedSpace (G p)] [∀ p, SecondCountableTopology (G p)]
      [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)]
      (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure]
      (e : ∀ p, G p ≃* (D.localCocycle (v p)).Extension), (∀ p, Continuous (e p)) →
    ∀ (U : S → Type) [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
      (ρ : ∀ p, Representation ℂ (G p) (U p)) (ha : ∀ p, IsAdmissible (ρ p)),
    (∀ p, (ρ p).IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν (ρ p)
      ((D.localEmbedding (v p)).comp (e p).toMonoidHom) X) →
    let ι := fun p => (RestrictedProduct.mulSingleMonoidHom D.liftedLevel (v p)).comp (e p).toMonoidHom
    let P := (fixedSpace π (kpOutsideLevel D.liftedLevel (Set.range v))).starProjection
    ∃ (hn : ∀ b x, ‖π b x‖ = ‖x‖) (hc : ∀ p x, Continuous fun g => π (ι p g) x),
    (∀ w, OccurrencesSeparate π (ι w) (ρ w)) ∧
    (∀ w w', w ≠ w' → ∀ g h, Commute (π (ι w g)) (π (ι w' h))) ∧
    (∀ w g, Commute P (π (ι w g))) ∧
    P ≠ 0 ∧ ∀ (L : X →L[ℂ] X) (Y : W →L[ℂ] W), (∀ b, Commute L (π b)) →
      L ∘L W.subtypeL = W.subtypeL ∘L Y → IsTraceClass (E := W) Y →
    ∀ f : ∀ p, SchwartzBruhat (G p),
    let Z := localProd μ π ι hn hc (fun p => (ha p).1) (Finset.univ : Finset S).toList
      (fun p => Hecke.integratedAction (μ p) (ρ p) (ha p).1 (f p)) ∘L (L ∘L P)
    IsTraceClass (E := X) Z ∧ operatorTrace (E := X) Z =
      (∏ p, Character.distribution (μ p) (ρ p) (ha p) (f p)) * operatorTrace (E := W) Y := by
  intro K _ _ n r _ A _ _ D σ _ _ hr hA hσ hOpen hπ ν hν _ X hX R B π H W hW hlevel
    S _ _ v hv hout G _ _ _ _ _ _ _ _ _ μ _ e hec U _ _ ρ ha hρ ι P
  let := D.adelicTopology
  let : CompleteSpace X := hX.1.completeSpace_coe
  let : CompleteSpace W := hW.2.1.completeSpace_coe
  let : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hX.2.1
  let V := kpArchimedeanPlaces K
  have hu : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    restrictAction_inner (kpL2RightOperator ν hν) X hX.2.2.1
      (fun g => (kpL2RightTranslate ν hν g).inner_map_map)
  have hc : ∀ x, Continuous fun b => π b x := fun x =>
    ((continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x.val).comp
      (D.continuous_coverMap.comp (D.continuous_restrictIn Vᶜ))).subtype_mk _
  have hcomm : ∀ h b, Commute (H h) (π b) := fun h b =>
    (kpCommute_archimedean_finite D h.val (B b) h.property
      (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D b)).map R
  have hi : ∀ Q : Submodule ℂ X, IsClosed (Q : Set X) → (∀ b, ∀ x ∈ Q, π b x ∈ Q) →
      (∀ h, ∀ x ∈ Q, H h x ∈ Q) → Q = ⊥ ∨ Q = ⊤ := by
    intro Q hQ hb hh
    apply restrictAction_irreducible (kpL2RightOperator ν hν) X hX.2.2.1 hX.2.2.2 Q hQ
    intro g x hx
    obtain ⟨b, rfl⟩ := D.coverMap_surjective g
    change R (D.coverMap b) x ∈ Q
    rw [← D.coverMap_restrictIn_mul_restrictIn_compl V b, map_mul]
    exact hh ⟨_, kpArchPartMem D hr b⟩ _ (hb b x hx)
  let p := fun i => π.comp (RestrictedProduct.mulSingleMonoidHom D.liftedLevel i)
  have he (i) (hi : i ∉ V) : p i = R.comp (D.localEmbedding i) := by
    ext1 g
    change R (D.coverMap (D.restrictIn Vᶜ (RestrictedProduct.mulSingle D.liftedLevel i g))) = _
    rw [D.restrictIn_single, ite_eq_left (Set.mem_compl hi)]
    rfl
  have hsep (w : S) : OccurrencesSeparate π (ι w) (ρ w) := by
    apply separate_by_ranges
    apply kpDenseRestrictedIntertwiners (ρ w) X hX.1 (π.comp (ι w))
    refine (hρ w).2.2.trans (Submodule.topologicalClosure_mono ?_)
    refine iSup_le fun T => iSup_le fun hT => le_iSup₂_of_le T ⟨hT.1, ?_⟩ le_rfl
    intro g x
    change T (ρ w g x) = (p (v w) (e w g) ⟨T x, hT.1 x⟩ : Lp ℂ 2 ν)
    rw [he _ (hv w)]
    exact hT.2 g x
  have ht : ∃ T : Finset (KTheory.NumberFieldPlace K), fixedSpace π (kpOutsideLevel D.liftedLevel T) ≠ ⊥ := by
    obtain ⟨T, hT⟩ := hlevel
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hW.1
    refine ⟨T, (Submodule.ne_bot_iff _).mpr ⟨x, mem_fixedSpace.mpr ?_, hx0⟩⟩
    intro b hb
    apply hT (D.restrictIn Vᶜ b) _ x hx
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · by_cases h : i ∈ Vᶜ
      · rw [D.restrictIn_apply_of_mem _ h]; exact hb.1 i
      · rw [D.restrictIn_apply_of_notMem _ h]; exact (D.liftedLevel i).one_mem
    · by_cases h : i ∈ Vᶜ
      · rw [D.restrictIn_apply_of_mem _ h]; exact hb.2 i hi
      · exact D.restrictIn_apply_of_notMem _ h
  have hlocal (i) (hi : i ∉ Set.range v) : fixedSpace (p i) (D.liftedLevel i) ≠ ⊥ ∧
      ∀ g, ∃ c : ℂ, heckeOp (p i) (D.liftedLevel i) g = c • 1 := by
    by_cases h : i ∈ V
    · have htr (g) : p i g = 1 := by
        change R (D.coverMap (D.restrictIn Vᶜ (RestrictedProduct.mulSingle D.liftedLevel i g))) = 1
        rw [D.restrictIn_single, ite_eq_right (Set.notMem_compl_iff.mpr h), map_one, map_one]
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      refine ⟨(Submodule.ne_bot_iff _).mpr ⟨x, mem_fixedSpace.mpr (fun k _ => by rw [htr]; rfl), hx⟩,
        fun g => ⟨1, ?_⟩⟩
      rw [one_smul]
      ext1 y
      rw [heckeOp_apply, htr]
      exact proj_coe y
    obtain ⟨ho, hk, Y, _, _, τ, hadm, hirr, ⟨⟨j, hj, hj0⟩, hd⟩, hf, hd1⟩ := hout i hi h
    let L : OpenSubgroup (D.localCocycle i).Extension := ⟨D.liftedLevel i, ho⟩
    rw [he i h]
    let t := R.comp (D.localEmbedding i)
    constructor
    · apply local_fixed_of_intertwiner t τ hirr _ hf (j.codRestrict X hj.1)
      · exact fun g x => Subtype.ext (hj.2 g x)
      · intro h0
        exact hj0 (LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun h0 x))
    · have hd' : let Hom : Set (Y →ₗ[ℂ] X) := {T | ∀ g x, T (τ g x) = t g (T x)}
          (⨆ T ∈ Hom, LinearMap.range T).topologicalClosure = ⊤ := by
        apply kpDenseRestrictedIntertwiners τ X hX.1 t
        refine hd.trans (Submodule.topologicalClosure_mono ?_)
        exact iSup_le fun T => iSup_le fun hT => le_iSup₂_of_le T ⟨hT.1, hT.2⟩ le_rfl
      exact fun g => (kpIsotypicHeckeBound _ X t (fun g => hu _) Y τ hadm hd' L hk).2.2 hd1 _
        (heckeOp_mem g)
  obtain ⟨hp, hpp, hph, hpv, hdec⟩ := kpOutsideLevelCompression _ _ D.liftedLevel _ X π H
    (fun b => hu (B b)) (fun h => hu h.val) hcomm hi ht S v hlocal
  have hn : ∀ b x, ‖π b x‖ = ‖x‖ := fun b x => (kpL2RightTranslate ν hν (B b)).norm_map x.val
  have hct : ∀ w x, Continuous fun g => π (ι w g) x := fun w x =>
    (hc x).comp ((D.continuous_mulSingleMonoidHom (v w)).comp (hec w))
  have hdis : ∀ w w', w ≠ w' → ∀ g h, Commute (π (ι w g)) (π (ι w' h)) := by
    intro w w' hw g h
    exact (disjoint_single_commute D.liftedLevel (v.injective.ne hw) (e w g) (e w' h)).map π
  refine ⟨hn, hct, hsep, hdis, fun w g => hpv w (e w g), hp, ?_⟩
  intro L Y hL hLY hY f
  let τ := restrictAction H W hW.2.2.1
  have hW0 : W.subtypeL ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hW.1
    exact fun h => hx0 (DFunLike.congr_fun h (⟨x, hx⟩ : W))
  have hd : ∀ b, ∃ (y : ∀ w, G w) (c : ℂ), P * π b * P =
      c • (((Finset.univ : Finset S).toList.map fun w => π (ι w (y w))).prod * P) := by
    intro b
    obtain ⟨c, h⟩ := hdec b
    refine ⟨fun w => (e w).symm (b (v w)), c, ?_⟩
    have heq : (fun w => π (ι w ((e w).symm (b (v w))))) = fun w => p (v w) (b (v w)) := by
      funext w
      change p (v w) (e w ((e w).symm (b (v w)))) = _
      rw [MulEquiv.apply_symm_apply]
    rw [heq]
    exact h
  have hf := kpFiniteProductTrace (kpPureArchimedeanSubgroup D) D.RestrictedLocalCovers X W H π τ (fun h => hu h.val)
    (restrictAction_inner H W hW.2.2.1 (fun h => hu h.val))
    ⟨Submodule.nontrivial_iff_ne_bot.mpr hW.1, restrictAction_irreducible H W hW.2.2.1 hW.2.2.2⟩
    hcomm hi W.subtypeL hW0 (fun _ _ => rfl) S G μ ι U ρ ha hn hct (fun w => (hρ w).1)
    hsep hdis P hp hpp hph (fun w g => hpv w (e w g)) hd L Y hL
    (commutes_fixed_projection π (fun b => hu (B b)) (kpOutsideLevel D.liftedLevel (Set.range v)) L hL) hLY hY f
  exact hf

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 2000000 in
/-- The factorization without the auxiliary separation and commutation data. -/
theorem kpSummandProductTrace : KPSummandProductTraceStatement := by
  intro K _ _ n r _ A _ _ D σ _ _ hr hA hσ hOpen hπ ν hν _ X hX R B π H W hW hlevel
    S _ _ v hv hout G _ _ _ _ _ _ _ _ _ μ _ e hec U _ _ ρ ha hρ ι P
  obtain ⟨hn, hc, -, -, -, h⟩ := kpSummandProductTraceData K n r A D σ hr hA hσ hOpen hπ ν hν
    X hX W hW hlevel S v hv hout G μ e hec U ρ ha hρ
  exact ⟨hn, hc, h⟩

end Langlands.KazhdanPatterson
