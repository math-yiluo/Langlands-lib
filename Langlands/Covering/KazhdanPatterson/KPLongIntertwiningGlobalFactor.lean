import Langlands.Covering.KazhdanPatterson.KPLongIntertwiningAnalyticGluing
import Langlands.Covering.KazhdanPatterson.KPStarSectionSelmerSupport

/-! # Independence of the finite set of places in the long intertwining comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField KTheory
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open Langlands.Global.IwasawaWeightPlaceFactorization (IsIntegralOutside finiteComponent)
open Langlands.Global.FiniteCompletionSphericalWeight (mem_integralGL_iff)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal Classical

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "places(" S ")" => Finset.disjSum S (Finset.univ : Finset (NumberField.InfinitePlace K))
local notation "roots₊" => (Finset.univ.filter (fun ij : Fin (m + 1) × Fin (m + 1) =>
  Prod.fst ij < Prod.snd ij))

omit [NeZero n] in
private theorem finite_bad_liftedLevel (x : D.RestrictedLocalCovers) :
    {q : Global.FinitePlace K | x (.inl q) ∉ D.liftedLevel (.inl q)}.Finite :=
  Set.Finite.preimage (f := (Sum.inl : Global.FinitePlace K → V))
    Sum.inl_injective.injOn (eventually_cofinite.mp x.eventually)

/-- Enlarge a fixed finite set `S₀` so that both restricted families lie in the lifted levels
at every remaining finite place. -/
def kpLongIntertwiningIntegralPlaceSet (S₀ : Finset (Global.FinitePlace K))
    (x xb : D.RestrictedLocalCovers) : Finset (Global.FinitePlace K) :=
  S₀ ∪ (finite_bad_liftedLevel D x).toFinset ∪ (finite_bad_liftedLevel D xb).toFinset

omit [NeZero n] in
theorem kpLongIntertwiningIntegralPlaceSet_spec (S₀ : Finset (Global.FinitePlace K))
    (x xb : D.RestrictedLocalCovers) {S : Finset (Global.FinitePlace K)}
    (hS : kpLongIntertwiningIntegralPlaceSet D S₀ x xb ⊆ S) :
    S₀ ⊆ S ∧ ∀ q ∉ S, x (.inl q) ∈ D.liftedLevel (.inl q) ∧ xb (.inl q) ∈ D.liftedLevel (.inl q) := by
  refine ⟨fun q hq => hS (by simp [kpLongIntertwiningIntegralPlaceSet, hq]), fun q hq => ⟨?_, ?_⟩⟩
  · by_contra hb
    exact hq (hS (Finset.mem_union_left _ (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).mpr hb))))
  · by_contra hb
    exact hq (hS (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hb)))

/-- A family with level components at tame places outside `S` projects to a matrix integral
outside `S`. -/
theorem kpCoverMap_isIntegralOutside (S : Finset (Global.FinitePlace K))
    (hS : ∀ q ∉ S, (Sum.inl q : V) ∈ kpNumberFieldTamePlaces n)
    (x : D.RestrictedLocalCovers) (hx : ∀ q ∉ S, x (.inl q) ∈ D.liftedLevel (.inl q)) :
    IsIntegralOutside S (kpNumberFieldAdelicProjection D (D.coverMap x)) := by
  intro q hq
  let g := kpNumberFieldAdelicProjection D (D.coverMap x)
  have hl := ((D.mem_liftedLevel_iff (.inl q) _).mp (hx q hq)).2
  rw [adelicTameLinearLevel, ite_eq_left (hS q hq)] at hl
  rw [← kpAdelicGLEval_projection_coverMap D x (.inl q),
    GeneralLinearGroup.mem_integralSubgroup, ← map_inv] at hl
  rw [mem_integralGL_iff]
  constructor
  · intro i j
    exact (kpAdeleEval_inl_mem_iff q (g i j)).1 (hl.1 i j)
  · intro i j
    have h := (kpAdeleEval_inl_mem_iff q (g⁻¹ i j)).1 (hl.2 i j)
    change (finiteComponent q g)⁻¹ i j ∈ q.adicCompletionIntegers K
    rw [show (finiteComponent q g)⁻¹ = finiteComponent q g⁻¹ from (map_inv _ _).symm]
    exact h

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D
set_option hygiene false in
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "w₀" => (Fin.revPerm : Equiv.Perm (Fin (m + 1)))

set_option maxHeartbeats 950000 in
/-- For a flat star section whose finite-place spherical scalars are the indicated Hecke
quotients, the completed comparison defines a holomorphic factor independent of the finite
set used in the restriction. Global absolute integrability is assumed in the convergence
chamber. -/
theorem exists_kpLongIntertwiningGlobalFactor
    (c : ℤ)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin (m + 1) → ℝ}
    (hl : IsKPEisensteinExponent D c ω l) (hla : StrictAnti l)
    {H : Subgroup D.cocycle.Extension} (hc : kpPowerCenterPreimage D c ≤ H)
    (hB : H ≤ borelPreimage p)
    {ω' : H →* ℂˣ} (hω' : IsKPStarCharacter D c σ H hc ω ω')
    {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ (letI := D.adelicTopology; borelInducedFunctions p U H hB ω'))
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : @Measure.IsAddHaarMeasure (Adeles K) _ _ (borel (Adeles K)) μ)
    (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K)
    (Λ : Fin (m + 1) → Fin (m + 1) → ℂ → ℂ)
    (hΛ : ∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (k : Fin (m + 1) → Fin (m + 1) → ℕ)
    (hk : ∀ i j, i < j → (k i j : ℝ) = (n : ℝ) * (l i - l j))
    (hχ : ∀ i j, i < j → ∀ x : Ideles K, ((χ i j).onIdeles x : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k i j)
    (S₀ : Finset (Global.FinitePlace K))
    (hS₀ : ∀ q ∉ S₀, (Sum.inl q : V) ∈ kpNumberFieldTamePlaces n)
    (μv : ∀ q : Global.FinitePlace K, @Measure (F (.inl q)) (borel (F (.inl q))))
    (hμv : ∀ q, IsKPPlaceHaar (.inl q) (μv q))
    (hΦ : ∀ ν ∈ kpEisensteinConvergenceSet l,
      ∃ Φ : ∀ v, (D.localCocycle v).Extension → ℂ,
        (∀ v ∉ places(S₀), ∀ z ∈ D.liftedLevel v, Φ v z = 1) ∧
        (∀ q ∉ S₀, ∀ z ∈ D.liftedLevel (.inl q), ∀ y, Φ (.inl q) (y * z) = Φ (.inl q) y) ∧
        (∀ y : D.RestrictedLocalCovers, flatBorelFamily p f ν (D.coverMap y) = ∏ᶠ v, Φ v (y v)) ∧
        ∀ q ∉ S₀, kpLocalLongIntertwiningAtOne D hA (.inl q) (μv q) (Φ (.inl q)) =
          kpFinitePlaceLongSphericalFactor (n := n) q χ ν)
    (hint : ∀ ν ∈ kpEisensteinConvergenceSet l, ∀ x : D.cocycle.Extension,
      (letI := D.adelicTopology
       letI : MeasurableSpace (Adeles K) := borel (Adeles K)
       Integrable (borelIntertwiningIntegrand U w₀ (flatBorelFamily p f ν) x)
         (Measure.pi fun _ => μ))) :
    ∃ (E : D.cocycle.Extension → (Fin (m + 1) → ℂ) → ℂ) (B : ℝ),
      (∀ x, DifferentiableOn ℂ (E x) (kpExceptionalIntertwiningChamber l)) ∧
      (∀ x xb : D.RestrictedLocalCovers,
        D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹ →
        ∀ S, kpLongIntertwiningIntegralPlaceSet D S₀ x xb ⊆ S →
          ∀ ν ∈ kpExceptionalIntertwiningChamber l,
            E (D.coverMap x) ν ≠ 0 ↔
              kpPlaceSetNormalizedLongIntertwining D hOpen hπ hA σ hσ μ S f ν (D.coverMap x) ≠ 0) ∧
      ∀ ν ∈ kpLongIntertwiningComparisonSet l n B,
        (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) ≠ 0 ∧
        ∀ x : D.cocycle.Extension,
          (∏ ij ∈ roots₊, Λ ij.1 ij.2 (1 + n * (ν ij.1 - ν ij.2))) *
            kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w₀ (flatBorelFamily p f ν) ν x =
          (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) * E x ν := by
  let := D.adelicTopology
  obtain ⟨E₀, B, hdiff, hne, hE⟩ :=
    exists_kpPlaceSetNormalizedLongSphericalFactor D hOpen hπ hA σ hσ c hl hc hB hω' hf μ hμ
      χ Λ hΛ k hk hχ
  have cmp (x xb : D.RestrictedLocalCovers)
      (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹)
      (S : Finset (Global.FinitePlace K)) (hS : kpLongIntertwiningIntegralPlaceSet D S₀ x xb ⊆ S)
      (ν : Fin (m + 1) → ℂ) (hν : ν ∈ kpLongIntertwiningComparisonSet l n B) :
      (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) ≠ 0 ∧
      (∏ ij ∈ roots₊, Λ ij.1 ij.2 (1 + n * (ν ij.1 - ν ij.2))) *
        kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w₀ (flatBorelFamily p f ν) ν (D.coverMap x) =
      (∏ ij ∈ roots₊, Λ ij.1 ij.2 (n * (ν ij.1 - ν ij.2))) * E₀ S (D.coverMap x) ν := by
    obtain ⟨hsub, hL⟩ := kpLongIntertwiningIntegralPlaceSet_spec D S₀ x xb hS
    have hS' q (hq : q ∉ S) : q ∉ S₀ := fun h => hq (hsub h)
    have hplaces : places(S₀) ⊆ places(S) := by
      intro v hv
      cases v with
      | inl q => exact Finset.inl_mem_disjSum.mpr (hsub (Finset.inl_mem_disjSum.mp hv))
      | inr v => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
    have hx (v : V) (hv : v ∉ places(S)) : x v ∈ D.liftedLevel v := by
      cases v with
      | inl q => exact (hL q fun hq => hv (Finset.inl_mem_disjSum.mpr hq)).1
      | inr v => exact (hv (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim
    obtain ⟨Φ, hΦ1, hΦr, hΦprod, hΦloc⟩ := hΦ ν hν.1
    exact hE ν hν.2 S (fun q hq => hS₀ q (hS' q hq)) μv hμv Φ
      (fun v hv => hΦ1 v fun h => hv (hplaces h))
      (fun q hq => hΦr q (hS' q hq)) hΦprod (fun q hq => hΦloc q (hS' q hq))
      x xb hx hxb (fun q hq => (hL q hq).2) (hint ν hν.1 _)
  have hol (x xb : D.RestrictedLocalCovers)
      (S : Finset (Global.FinitePlace K)) (hS : kpLongIntertwiningIntegralPlaceSet D S₀ x xb ⊆ S) :
      DifferentiableOn ℂ (E₀ S (D.coverMap x)) (kpExceptionalIntertwiningChamber l) := by
    obtain ⟨hsub, hL⟩ := kpLongIntertwiningIntegralPlaceSet_spec D S₀ x xb hS
    exact hdiff S _ (kpCoverMap_isIntegralOutside D S (fun q hq => hS₀ q (fun h => hq (hsub h)))
      x (fun q hq => (hL q hq).1))
  obtain ⟨xb₀, hxb₀⟩ := D.coverMap_surjective ((σ (GroupScheme.GeneralLinear.permGL K w₀))⁻¹)
  choose y hy using D.coverMap_surjective
  let Sx (x : D.cocycle.Extension) := kpLongIntertwiningIntegralPlaceSet D S₀ (y x) xb₀
  let E (x : D.cocycle.Extension) := E₀ (Sx x) x
  have hEd (x : D.cocycle.Extension) :
      DifferentiableOn ℂ (E x) (kpExceptionalIntertwiningChamber l) := by
    simpa only [hy x] using hol (y x) xb₀ (Sx x) (Finset.Subset.refl _)
  have hcmp (x : D.cocycle.Extension) (ν : Fin (m + 1) → ℂ)
      (hν : ν ∈ kpLongIntertwiningComparisonSet l n B) :=
    cmp (y x) xb₀ hxb₀ (Sx x) (Finset.Subset.refl _) ν hν
  refine ⟨E, B, hEd, ?_, ?_⟩
  · intro x xb hxb S hS ν hν
    have he : EqOn (E (D.coverMap x)) (E₀ S (D.coverMap x))
        (kpExceptionalIntertwiningChamber l) := by
      refine eqOn_kpExceptionalIntertwiningChamber_of_comparison hla n B (hEd _) (hol x xb S hS) ?_
      intro z hz
      obtain ⟨hnz, ha⟩ := cmp x xb hxb S hS z hz
      have hb := (hcmp (D.coverMap x) z hz).2
      rw [hy] at hb
      exact mul_left_cancel₀ hnz (hb.symm.trans ha)
    rw [he hν]
    exact hne _ _ _ hν
  · intro ν hν
    refine ⟨(hcmp 1 ν hν).1, fun x => ?_⟩
    simpa only [hy x] using (hcmp x ν hν).2

end Langlands.KazhdanPatterson
