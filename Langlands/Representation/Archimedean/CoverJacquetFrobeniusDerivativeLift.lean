import Langlands.Representation.Archimedean.CoverJacquetFrobeniusDerivativeFactor
import Langlands.Representation.Archimedean.CoverJacquetFrobeniusUnitary
import Langlands.Representation.Archimedean.CoverInducedCompactHaarProjection

/-! # Smooth Frobenius lifts from compact derivative bounds -/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup
  MeasureTheory Multiplicative Set
open Langlands.HarmonicAnalysis.Distribution.RenardHecke
open scoped InnerProductSpace

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)
  [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.realKAlgebra
local notation "γ" => R.compactOneParameter p
local notation "τ" => d.inducing.action
local notation "W" => d.inducing.Space
local notation "H" => Lp W 2 ν
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "c" => d.frobeniusCompactTest ν μ
local notation "η" => P.hermitianDualExponent d.normalizedExponent
local notation "S" => P.inducedSmooth p τ η
local notation "e" => minimalCoverInducedCompactRestrictionEquiv p P hp τ hP η
local notation "i" => inducedFamilyCompactToLp p P hp τ ν
local notation "J" => ContinuousMap.toLp (E := W) 2 ν ℂ
local notation "Dᵣ" => R.coverCompactRightWordDerivative p
local notation "Dₗ" => R.coverCompactLeftWordDerivative p

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology K] in
include hp in
private theorem leftDerivative_inverseOrbit (u : C(K, π.Space)) (hu : IsSmoothAlong γ u)
    (horbit : ∀ k : K, u k = π.action (k : E)⁻¹ (u 1)) (l : List 𝔨) (k : K) :
    Dₗ l u k = π.action (k : E)⁻¹ (Dₗ l u 1) := by
  let T : C(K, π.Space) →L[ℝ] C(K, π.Space) := compactRightTranslateCLM k
  let A := ((π.action (k : E)⁻¹).restrictScalars ℝ).compLeftContinuous ℝ K
  have hT (a : K) (f : C(K, π.Space)) :
      T (compactLeftTranslate a f) = compactLeftTranslate a (T f) := by
    ext b
    simp only [T, compactRightTranslateCLM_apply, compactRightTranslate_apply,
      compactLeftTranslate_apply, mul_assoc]
  have hA (a : K) (f : C(K, π.Space)) :
      A (compactLeftTranslate a f) = compactLeftTranslate a (A f) := by
    ext b
    rfl
  have he : T u = A u := by
    ext b
    change u (b * k) = π.action (k : E)⁻¹ (u b)
    rw [horbit (b * k), horbit b, Subgroup.coe_mul, mul_inv_rev, map_mul]
    rfl
  have hl := (R.coverCompactLeftWordDerivative_map p hp T hT u hu).2 l
  rw [he, (R.coverCompactLeftWordDerivative_map p hp A hA u hu).2 l] at hl
  have h := congrArg (fun f : C(K, π.Space) => f 1) hl.symm
  change Dₗ l u (1 * k) = π.action (k : E)⁻¹ (Dₗ l u 1) at h
  simpa only [one_mul] using h

set_option maxHeartbeats 700000 in
private theorem exists_smoothRepresentative_of_inverseOrbit [T2Space (R.coverMaximalCompact p)]
    (B : π.Space →L[ℂ] H)
    (hB : ∀ (k : K) x, B (π.action (k : E) x) = compactLeftRegular ν k (B x))
    (u : C(K, π.Space)) (hu : IsSmoothAlong γ u)
    (horbit : ∀ k : K, u k = π.action (k : E)⁻¹ (u 1)) :
    ∃ f : C(K, W), J f = B (u 1) ∧ IsSmoothAlong γ f := by
  let U := d.frobeniusLpLeftDerivatives ν B u
  have hU : R.IsCoverCompactL2LeftDerivativeFamily p ν U := by
    intro X l
    have h := (R.coverCompactLeftWordDerivative_properties p hp u hu l).2 X
    have h₁ : HasDerivAt (fun t : ℝ => Dₗ l u (γ X (ofAdd t))) (Dₗ (X :: l) u 1) 0 := by
      simpa only [comp_def, ContinuousMap.evalCLM_apply, compactLeftTranslate_apply, mul_one]
        using (ContinuousMap.evalCLM ℝ (1 : K)).hasFDerivAt.comp_hasDerivAt 0 h
    refine ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₁).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    symm
    change B (Dₗ l u (γ X (ofAdd t))) =
      compactLeftRegular ν (γ X (ofAdd t))⁻¹ (B (Dₗ l u 1))
    rw [leftDerivative_inverseOrbit (hp := hp) u hu horbit l]
    exact hB (γ X (ofAdd t))⁻¹ (Dₗ l u 1)
  exact ⟨R.coverCompactL2DerivativeRepresentative p ν hp [] U,
    R.toLp_coverCompactL2DerivativeRepresentative p ν hp U hU [],
    R.isSmoothAlong_coverCompactL2DerivativeRepresentative p ν hp U hU⟩

variable [SecondCountableTopology E] (hR : R.IsInnerType)

local notation "L" => d.frobeniusSectionEvaluation ν μ hP hR

set_option maxHeartbeats 700000 in
private theorem inner_frobeniusSectionEvaluation (v : V) (F : S) :
    ⟪j v, L F⟫_ℂ = ⟪J (c v), i (e F)⟫_ℂ := by
  have h := d.inner_frobeniusHilbertLift_translate ν μ hP hR (e F) 1 v
  have ht : ⟪j v, L F⟫_ℂ = ∫ k : K, ⟪c v k, (e F) k⟫_ℂ ∂ν := by
    change ⟪j v, d.frobeniusHilbertLift ν μ hP hR (e F)⟫_ℂ = _
    simpa only [map_one, one_apply_eq_self, inv_one, one_mul, d.frobeniusSectionAt_compact,
      d.frobeniusCompactTest_apply] using h
  rw [ht, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν (c v),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν
      (inducedFamilyCompactRightWord p P hp τ [] (e F))] with k hu hv
  rw [hu]
  change ⟪c v k, (e F) k⟫_ℂ =
    ⟪c v k, (J (inducedFamilyCompactRightWord p P hp τ [] (e F)) : K → W) k⟫_ℂ
  rw [hv, inducedFamilyCompactRightWord_nil_apply]

set_option maxHeartbeats 850000 in
private theorem exists_frobeniusSectionEvaluation_of_pairing [T2Space (R.coverMaximalCompact p)]
    (x : π.Space) (f : C(K, W)) (hf : IsSmoothAlong γ f)
    (hpair : ∀ v, ⟪J (c v), J f⟫_ℂ = ⟪j v, x⟫_ℂ) : ∃ F : S, L F = x := by
  let M := inducedFamilyCompactHaarClosure p P hp τ ν ⊤
  let : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hM (k : K) (z : H) (hz : z ∈ M) : compactLeftRegular ν k z ∈ M := by
    let N := (⊤ : Submodule ℂ (InducedFamilyCompactPicture p P τ)).map (i).toLinearMap
    have hmap : MapsTo (compactLeftRegular ν k) (N : Set H) (N : Set H) := by
      rintro _ ⟨a, _, rfl⟩
      exact ⟨inducedFamilyCompactAction p P τ k a, Submodule.mem_top,
        inducedFamilyCompactToLp_action p P hp τ ν k a⟩
    exact hmap.closure (compactLeftRegular ν k).continuous hz
  let T := M.starProjection
  have hT (k : K) (z : H) : T (compactLeftRegular ν k z) = compactLeftRegular ν k (T z) :=
    congrArg (fun F : H →L[ℂ] H => F z)
      (commute_starProjection_compactLeftRegular ν M hM k).eq
  let f' := R.coverCompactL2SmoothMap p ν hp T f
  have hJ : J f' = T (J f) := R.toLp_coverCompactL2SmoothMap p ν hp T hT f hf
  have hf' : IsSmoothAlong γ f' := R.isSmoothAlong_coverCompactL2SmoothMap p ν hp T hT f hf
  have hcov : J f' ∈ minimalCompactHaar p P hP τ ν := by
    rw [hJ]
    exact inducedFamilyCompactHaarClosure_le_minimalCompactHaar p P hp τ ν hP ⊤
      (M.starProjection_apply_mem _)
  obtain ⟨z, hz⟩ := exists_inducedFamilyCompactToLp_eq_of_minimal p P hp hP τ ν f' hf' hcov
  refine ⟨(e).symm z, (R.denseRange_coverCompactFiniteInclusion p hp π ν μ).eq_of_inner_right ℂ
    fun v => ?_⟩
  have hc : J (c v) ∈ M := by
    let F := d.frobeniusSectionAt ν μ hP d.normalizedExponent v
    let z₀ := minimalCoverInducedCompactRestrictionEquiv p P hp τ hP d.normalizedExponent F
    apply Submodule.le_topologicalClosure
    refine ⟨z₀, Submodule.mem_top, ?_⟩
    change J (inducedFamilyCompactRightWord p P hp τ [] z₀) = J (c v)
    congr 1
    ext k
    rw [inducedFamilyCompactRightWord_nil_apply, minimalCoverInducedCompactRestrictionEquiv_apply,
      d.frobeniusCompactTest_apply]
    exact d.frobeniusSectionAt_compact ν μ hP d.normalizedExponent v k
  rw [d.inner_frobeniusSectionEvaluation ν μ hP hR, (e).apply_symm_apply, hz, hJ]
  change ⟪J (c v), M.starProjection (J f)⟫_ℂ = ⟪j v, x⟫_ℂ
  rw [← M.inner_starProjection_left_eq_right, M.starProjection_eq_self_iff.mpr hc, hpair]

/-- The sum of formal adjoints of compact right derivatives applied to a tuple
of representatives. The integration by parts identity holds on smooth inputs. -/
def frobeniusDerivativeReconstruction {n : ℕ} (word : Fin n → List 𝔨)
    (f : Fin n → C(K, W)) : C(K, W) :=
  ∑ a, ((-1 : ℂ) ^ (word a).length) • Dᵣ (word a).reverse (f a)

set_option maxHeartbeats 850000 in
/-- A compact derivative bound supplies a smooth preimage of the value at the identity
of each smooth compact inverse orbit. -/
theorem exists_frobeniusSectionEvaluation_of_derivativeBound {n : ℕ} (word : Fin n → List 𝔨)
    (C : ℝ) (hbound : ∀ v, ‖j v‖ ≤ C * ‖d.frobeniusCompactDerivativeTests ν μ hP word v‖)
    (u : C(K, π.Space)) (hu : IsSmoothAlong γ u)
    (horbit : ∀ k : K, u k = π.action (k : E)⁻¹ (u 1)) : ∃ F : S, L F = u 1 := by
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : T2Space K := inferInstance
  let : ν.IsMulRightInvariant := isMulRightInvariant_of_compact ν
  obtain ⟨B, hB, hK⟩ := d.exists_frobeniusCompactDerivativeFactor ν μ hP word C hbound
  have he (a : Fin n) : ∃ f : C(K, W), J f = B (u 1) a ∧ IsSmoothAlong γ f :=
    d.exists_smoothRepresentative_of_inverseOrbit ν
      ((PiLp.proj 2 (fun _ : Fin n => H) (𝕜 := ℂ) a).comp B) (fun k x => hK k x a) u hu horbit
  choose f hJ hf using he
  let g (a : Fin n) : C(K, W) := ((-1 : ℂ) ^ (word a).length) • Dᵣ (word a).reverse (f a)
  have hg (a : Fin n) : IsSmoothAlong γ (g a) :=
    (R.isSmoothAlong_coverCompactRightWordDerivative p hp (f a) (hf a) (word a).reverse).const_smul _
  have hsum (A : Finset (Fin n)) : IsSmoothAlong γ (⇑(∑ a ∈ A, g a)) := by
    induction A using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isSmoothAlong_zero
    | @insert a A ha ih =>
      rw [Finset.sum_insert ha]
      exact (hg a).add ih
  refine d.exists_frobeniusSectionEvaluation_of_pairing ν μ hP hR (u 1)
    (d.frobeniusDerivativeReconstruction word f) (hsum Finset.univ) fun v => ?_
  calc
    ⟪J (c v), J (∑ a, g a)⟫_ℂ = ∑ a, ⟪J (c v), J (g a)⟫_ℂ := by
      rw [map_sum, inner_sum]
    _ = ∑ a, ⟪J (Dᵣ (word a) (c v)), B (u 1) a⟫_ℂ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hJ a]
      exact (R.inner_toLp_coverCompactRightWordDerivative p hp ν (word a) (c v) (f a)
        (d.isSmoothAlong_frobeniusCompactTest ν μ hP v) (hf a)).symm
    _ = ⟪j v, u 1⟫_ℂ := by
      have ht (a : Fin n) : d.frobeniusCompactDerivativeTests ν μ hP word v a =
          J (Dᵣ (word a) (c v)) := rfl
      simpa only [PiLp.inner_apply, ht] using hB v (u 1)

variable {Q : ParabolicPair R} (hQ : Q.splitPart = ⊥)

local notation "σ" => MonoidHom.comp π.action (Subgroup.subtype (Q.coverM p))

set_option maxHeartbeats 850000 in
/-- A compact derivative bound implies surjectivity of the smooth Frobenius lift onto
sections for a full pair. -/
theorem surjective_frobeniusSmoothLift_of_derivativeBound (hM : Q.coverM p = ⊤)
    {n : ℕ} (word : Fin n → List 𝔨) (C : ℝ)
    (hbound : ∀ v, ‖j v‖ ≤ C * ‖d.frobeniusCompactDerivativeTests ν μ hP word v‖) :
    Surjective (d.frobeniusSmoothLift ν μ hP hR hQ) := by
  intro F₀
  have hF (g : E) : F₀.val g = π.action g⁻¹ (F₀.val 1) := by
    let m : Q.coverM p := ⟨g, hM ▸ Subgroup.mem_top g⟩
    have h := F₀.property.2 1 m 0 1
    simp only [one_mul, Q.coverA_zero p hp, mul_one, map_zero, Complex.ofReal_zero,
      add_zero, neg_zero, Complex.exp_zero, one_smul, Subgroup.coe_one] at h
    exact h
  let u := Q.inducedSmoothTranslateCompact p F₀ 1
  have h₀ (k : K) : u k = F₀.val k := by
    change F₀.val ((1 : E)⁻¹ * (k : E)) = F₀.val k
    rw [inv_one, one_mul]
  let v := coverInducedCompactRestrictionEquiv p Q hp σ F₀
  have hv : (u : K → π.Space) = (inducedFamilyToCompactSmooth p hp Q σ v).val := by
    funext k
    rw [h₀, inducedFamilyToCompactSmooth_apply]
    rfl
  have hu : IsSmoothAlong γ u := hv ▸ (inducedFamilyToCompactSmooth p hp Q σ v).property.1
  have horbit (k : K) : u k = π.action (k : E)⁻¹ (u 1) := by
    rw [h₀, h₀, hF]
    rfl
  obtain ⟨F, h⟩ := d.exists_frobeniusSectionEvaluation_of_derivativeBound ν μ hP hR
    word C hbound u hu horbit
  refine ⟨F, Subtype.ext (funext fun g => ?_)⟩
  rw [d.frobeniusSmoothLift_apply ν μ hP hR hQ, h, h₀]
  exact (hF g).symm

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
