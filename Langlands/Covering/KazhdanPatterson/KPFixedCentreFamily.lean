import Langlands.Covering.KazhdanPatterson.KPFixedCentreGlobalLiftStatement
import Langlands.Covering.KazhdanPatterson.KPCuspidalGlobalCorrespondenceStatement
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Orthogonal families with prescribed local occurrences -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis MeasureTheory Langlands.Global
attribute [local instance] trivialCoefficientAction

section General

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}

open scoped InnerProductSpace
local notation "H" => Lp ℂ 2 ν



/-- An orthogonal family of genuine discrete representations spanning all
those with property `B`, and having that same property. -/
def IsKPDiscreteFamily (hν : IsKPQuotientRightInvariant D σ ν) (ε : A →* ℂˣ)
    (B : Submodule ℂ H → Prop) (F : Set (Submodule ℂ H)) : Prop :=
  (∀ X ∈ F, IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ B X) ∧
  F.Pairwise (fun X Y => X ⟂ Y) ∧
  ∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y → B Y →
    Y ≤ (sSup F).topologicalClosure

/-- Restricting an orthogonal sum to a subfamily still spans any subspace
orthogonal to the excluded summands. -/
private theorem le_closedSpan_of_orthogonal_excluded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F G : Set (Submodule ℂ E)} (hF : F.Pairwise (fun X Y => X ⟂ Y)) (hG : G ⊆ F)
    {V : Submodule ℂ E} (hv : V ≤ (sSup F).topologicalClosure)
    (hex : ∀ X ∈ F, X ∉ G → V ⟂ X) : V ≤ (sSup G).topologicalClosure := by
  let M := (sSup G).topologicalClosure
  let N := (sSup F).topologicalClosure
  let : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmn : M ≤ N := Submodule.topologicalClosure_mono (sSup_le fun X hx => le_sSup (hG hx))
  intro x hx
  have hm := M.starProjection_apply_mem x
  have hperp : x - M.starProjection x ∈ Nᗮ := by
    change _ ∈ (sSup F).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, sSup_eq_iSup', ← Submodule.iInf_orthogonal]
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    by_cases hi : i.val ∈ G
    · have hle : i.val ≤ M := (le_sSup hi).trans (Submodule.le_topologicalClosure _)
      exact Submodule.orthogonal_le hle (M.sub_starProjection_mem_orthogonal x)
    · have hle : M ≤ i.valᗮ := by
        refine Submodule.topologicalClosure_minimal _ (sSup_le fun Y hy => ?_) i.val.isClosed_orthogonal
        exact (hF (hG hy) i.property (fun e => hi (e ▸ hy))).le
      exact i.valᗮ.sub_mem ((hex _ i.property hi).le hx) (hle hm)
  have he : x - M.starProjection x ∈ N ⊓ Nᗮ := ⟨N.sub_mem (hv hx) (hmn hm), hperp⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at he
  rw [he]
  exact hm

set_option maxHeartbeats 800000 in
/-- Every property stable under unitary equivalence cuts out a spanning
orthogonal family, with no countability assumption on the spectrum. -/
theorem exists_kpDiscreteFamily (hν : IsKPQuotientRightInvariant D σ ν) (ε : A →* ℂˣ)
    (B : Submodule ℂ H → Prop)
    (hB : ∀ X Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y →
      IsKPL2UnitarilyEquivalent ν hν X Y → B Y → B X) :
    ∃ F, IsKPDiscreteFamily hν ε B F := by
  obtain ⟨F, hF, hort, hspan⟩ := exists_orthogonal_irreducible_family (kpL2RightAction ν hν)
    (fun g x => (kpL2RightTranslate ν hν g).norm_map x)
  let G := {X ∈ F | IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧ B X}
  have hG : G ⊆ F := fun _ h => h.1
  refine ⟨G, fun X hx => hx.2, hort.mono hG, ?_⟩
  intro Y hy hb
  refine le_closedSpan_of_orthogonal_excluded hort hG ?_ ?_
  · rw [hspan]
    exact (le_sSup (s := {V | IsIrreducibleSubrepresentation (kpL2RightAction ν hν) V}) hy.2).trans
      (Submodule.le_topologicalClosure _)
  · intro X hx hno
    by_contra hn
    have hxirr := hF X hx
    have hdis : IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧
        IsKPL2UnitarilyEquivalent ν hν X Y := by
      have hnorm : ∀ g (x : H), ‖kpL2RightAction ν hν g x‖ = ‖x‖ :=
        fun g x => (kpL2RightTranslate ν hν g).norm_map x
      obtain ⟨u, hu⟩ := exists_linearIsometryEquiv_of_inner_ne_zero
        (kpL2RightAction ν hν) hnorm hy.2 hxirr
        (1 : H →L[ℂ] H) 1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by
          by_contra! h
          apply hn
          exact fun y hy' => (Submodule.mem_orthogonal' X y).mpr fun x hx' => h y hy' x hx')
      refine ⟨⟨?_, hxirr⟩, u, hu⟩
      intro x hx' a
      obtain ⟨y, hy'⟩ := u.surjective ⟨x, hx'⟩
      have he := hu (NormalizedTwoCocycle.Extension.inl D.cocycle a) y ((ε a : ℂ) • y)
        (hy.1 y.property a).symm
      rw [map_smul, hy'] at he
      exact he.symm
    obtain ⟨hd, he⟩ := hdis
    exact hno ⟨hx, hd, hB X Y hy he hb⟩

variable {X Y : Submodule ℂ (Lp ℂ 2 ν)}

/-- The full central character is preserved under unitary equivalence. -/
theorem IsKPL2UnitarilyEquivalent.centralAction
    (hu : IsKPL2UnitarilyEquivalent ν hν X Y) (hz : HasKPCentralAction ν hν Ω Y) :
    HasKPCentralAction ν hν Ω X := by
  obtain ⟨u, h⟩ := hu
  intro z x hx
  obtain ⟨y, he⟩ := u.surjective ⟨x, hx⟩
  have heq := h z.val y ((Ω z : ℂ) • y) (hz z y y.property).symm
  rw [map_smul, he] at heq
  exact heq.symm

/-- An intertwining isometry of global subspaces transports all the local
intertwiners and preserves density of the sum of their images. -/
theorem IsKPL2UnitarilyEquivalent.isotypic
    {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G W} {j : G →* D.cocycle.Extension}
    (hu : IsKPL2UnitarilyEquivalent ν hν X Y) (hc : IsClosed (Y : Set H))
    (ht : IsKPL2RightTranslationIsotypic ν hν τ j Y) :
    IsKPL2RightTranslationIsotypic ν hν τ j X := by
  obtain ⟨u, h⟩ := hu
  let : CompleteSpace Y := hc.completeSpace_coe
  let L : H →L[ℂ] H := X.subtypeL.comp (u.toContinuousLinearEquiv.toContinuousLinearMap.comp
    Y.orthogonalProjectionOnto)
  have hL (y : Y) : L y = (u y : H) := by
    change (u (Y.orthogonalProjectionOnto y) : H) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  let Hom := fun Z : Submodule ℂ H => {T : W →ₗ[ℂ] H | (∀ x, T x ∈ Z) ∧
    ∀ g x, T (τ g x) = kpL2RightAction ν hν (j g) (T x)}
  have hmap (T : W →ₗ[ℂ] H) (hT : T ∈ Hom Y) : L.toLinearMap.comp T ∈ Hom X := by
    refine ⟨fun x => (u (Y.orthogonalProjectionOnto (T x))).property, ?_⟩
    intro g x
    change L (T (τ g x)) = kpL2RightAction ν hν (j g) (L (T x))
    rw [hL ⟨_, hT.1 (τ g x)⟩, hL ⟨_, hT.1 x⟩]
    exact h (j g) ⟨_, hT.1 x⟩ ⟨_, hT.1 (τ g x)⟩ (hT.2 g x)
  obtain ⟨⟨T, hT, hn⟩, hspan⟩ := ht
  refine ⟨⟨_, hmap T hT, ?_⟩, ?_⟩
  · intro he
    apply hn
    apply LinearMap.ext
    intro x
    have hz : L (T x) = 0 := LinearMap.congr_fun he x
    rw [hL ⟨_, hT.1 x⟩] at hz
    exact congrArg Subtype.val ((map_eq_zero_iff u u.injective).mp (Subtype.ext hz))
  · let M := (⨆ U ∈ Hom X, LinearMap.range U).topologicalClosure
    have hle : Y ≤ M.comap L.toLinearMap := by
      refine hspan.trans (Submodule.topologicalClosure_minimal _ ?_
        ((Submodule.isClosed_topologicalClosure _).preimage L.continuous))
      refine iSup₂_le fun U hU => ?_
      rintro _ ⟨w, rfl⟩
      exact (Submodule.le_topologicalClosure _)
        (Submodule.mem_iSup_of_mem (L.toLinearMap.comp U)
          (Submodule.mem_iSup_of_mem (hmap U hU) (LinearMap.mem_range_self _ w)))
    intro x hx
    obtain ⟨y, he⟩ := u.surjective ⟨x, hx⟩
    have hy : L y ∈ M := hle y.property
    rw [hL, he] at hy
    exact hy

end General

open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r' : ℕ} (c : ℤ)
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
variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

variable {σ : RationalGL K (r' + 1) →* (D₀).cocycle.Extension}
  (ν : Measure (KPAutomorphicQuotient D₀ σ)) (hν : IsKPQuotientRightInvariant D₀ σ ν)
  (S : CuspidalOperatorRealization K r') (Ω : Subgroup.center (D₀).cocycle.Extension →* ℂˣ)
  (a b : HeightOneSpectrum (𝓞 K))

local notation "L" => fun v => IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S
local notation "E" => fun v => IsKPFinitePlaceEllipticComponent hζ v c hc ρ hJ s hs ε hε ν hν

/-- An orthogonal family for the competitor condition in the two-place
comparison. This imposes no local lifting condition at either auxiliary
place and no condition at all in `T`. -/
theorem exists_kpFixedCentreCompetitorFamily (T : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ F, IsKPDiscreteFamily hν ε
      (fun X => HasKPCentralAction ν hν Ω X ∧ E a X ∧ E b X ∧
        ∀ v ∉ T, v ≠ a → v ≠ b → L v X) F := by
  apply exists_kpDiscreteFamily
  intro X Y hy hu hb
  have transport (v) (hv : E v Y) : E v X := by
    obtain ⟨Wt, W, _, _, _, _, τt, τ, hiso, hl, hsqt⟩ := hv
    exact ⟨Wt, W, _, _, _, _, τt, τ, hu.isotypic hy.2.1 hiso, hl, hsqt⟩
  refine ⟨hu.centralAction hb.1, transport a hb.2.1, transport b hb.2.2.1, ?_⟩
  intro v hv ha hb'
  obtain ⟨Wt, W, _, _, _, _, τt, τ, hiso, hcusp, hl⟩ := hb.2.2.2 v hv ha hb'
  exact ⟨Wt, W, _, _, _, _, τt, τ, hu.isotypic hy.2.1 hiso, hcusp, hl⟩

end Langlands.KazhdanPatterson
