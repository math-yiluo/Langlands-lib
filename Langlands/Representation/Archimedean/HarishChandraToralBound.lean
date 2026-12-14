import Langlands.Representation.Archimedean.RealAdjointCartanBounds
import Langlands.Representation.Archimedean.HarishChandraFixedSliceTests
import Langlands.Representation.Archimedean.HarishChandraRegularFixedCartan

/-! # From toral exponential bounds to a bound at a split element -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function LieAlgebra MeasureTheory Module NormedSpace Set
open scoped ContDiff Distributions Manifold Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold

namespace Langlands.Archimedean

open private isCompl_adjoint_fixed from Langlands.Representation.Archimedean.HarishChandraFixedSliceForm
open private map_exp_apply_of_intertwines from Langlands.Algebra.RealAdjointDisplacementInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "F(" a ")" => realAdjointFixedSubalgebra I a
local notation "Split(" a ")" => IsCompl (LinearMap.range (conjugationDifference I a))
  (LinearMap.ker (conjugationDifference I a))
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)
local notation "Test" => ManifoldTestFunction I G
private abbrev toralFixedModule (a : G) : Submodule ℝ E := (F(a)).toSubmodule
local notation "Fixed(" a ")" => toralFixedModule I a

/-- The absolute value of a group density with its discriminant normalization. -/
def normalizedRegularValue (Θ : G → ℂ) (g : G) : ℝ :=
  Real.sqrt |(shiftedAdjointCharpoly I g).coeff (adjointGeneralizedFixedDimension I g)| * ‖Θ g‖

/-- The separate bounds on toral exponential slices of full rank through `a`. -/
def HasToralExponentialBounds (Θ : G → ℂ) (a : G) : Prop :=
  ∀ C : LieSubalgebra ℝ 𝔤, C ≤ F(a) → IsToralLieSubalgebra C →
    finrank ℝ C = LieAlgebra.rank ℝ 𝔤 → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ x : (C.toSubmodule : Submodule ℝ E) in 𝓝 0,
        IsHarishChandraRegular I (a * boundarylessExponential I x.val) →
        normalizedRegularValue I Θ (a * boundarylessExponential I x.val) ≤ M

omit [I.Boundaryless] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem shiftedAdjointCharpoly_conjugation (a k : G) :
    shiftedAdjointCharpoly I (k * a * k⁻¹) = shiftedAdjointCharpoly I a := by
  let e : E ≃ₗ[ℝ] E := (groupTangentConjugationLieEquiv I k).toLinearEquiv
  let A : Module.End ℝ E := (groupTangentConjugation I a).toLinearMap
  let B : Module.End ℝ E := (groupTangentConjugation I (k * a * k⁻¹)).toLinearMap
  have hB : B = e.conj A := by
    apply LinearMap.ext
    intro x
    change (groupTangentConjugation I (k * a * k⁻¹)) x = _
    rw [groupTangentConjugation_mul, groupTangentConjugation_mul]
    rfl
  have hShift : B - 1 = e.conj (A - 1) := by
    rw [hB, map_sub]
    change e.conj A - 1 = e.conj A - e.conj LinearMap.id
    rw [LinearEquiv.conj_id]
    rfl
  change (B - 1).charpoly = (A - 1).charpoly
  rw [hShift, LinearEquiv.charpoly_conj]

theorem normalizedRegularValue_conjugation (hclass : IsHarishChandraClass (G := G) I)
    (μ : Measure G) [μ.IsHaarMeasure] {D : Test →ₗ[ℂ] ℂ}
    (hD : IsConjugationInvariantDistribution I D) {Θ : G → ℂ}
    (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ) (a k : G) :
    normalizedRegularValue I Θ (k * a * k⁻¹) = normalizedRegularValue I Θ a := by
  have hr : IsHarishChandraRegular I (k * a * k⁻¹) ↔ IsHarishChandraRegular I a := by
    rw [IsHarishChandraRegular, adjointGeneralizedFixedDimension_conjugation, IsHarishChandraRegular]
  have he : Θ (k * a * k⁻¹) = Θ a := by
    by_cases h : IsHarishChandraRegular I a
    · exact conjugation_regular_haar I μ hclass hD hΘ a k h (hr.mpr h)
    · exact (hΘ.2.1 (mt hr.mp h)).trans (hΘ.2.1 h).symm
  rw [normalizedRegularValue, normalizedRegularValue, shiftedAdjointCharpoly_conjugation,
    adjointGeneralizedFixedDimension_conjugation, he]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem mem_fixed_translated_of_commute (a : G) (x y : F(a)) (t : ℝ)
    (h : ⁅x, y⁆ = 0) : (y : 𝔤) ∈ F(translatedCentralizerExponential I a (t • x)) := by
  let k := boundarylessOneParameterSubgroup (x : 𝔤) (Multiplicative.ofAdd t)
  have hk : translatedCentralizerExponential I a (t • x) = a * k := by
    change a * boundarylessExponential I (t • ((x : 𝔤) : E)) = _
    rw [boundarylessExponential_smul_eq_time]
  have hky : groupTangentConjugation I k y = y :=
    groupTangentConjugation_boundarylessOneParameterSubgroup_apply_eq_self I (x : 𝔤) (y : 𝔤) t
      (congrArg Subtype.val h)
  rw [hk]
  change groupTangentConjugation I (a * k) y - y = 0
  rw [groupTangentConjugation_mul]
  change groupTangentConjugation I a (groupTangentConjugation I k y) - y = 0
  rw [hky]
  exact y.2

set_option maxHeartbeats 1400000 in
/-- The centralizer of a regular fixed direction lies in a full toral
subalgebra fixed by the base element. -/
theorem exists_toral_fixed_of_regular_direction (hclass : IsHarishChandraClass (G := G) I)
    (μ : Measure G) [μ.IsHaarMeasure] (a : G) (ha : Split(a))
    (x : F(a)) (hx : IsRegular ℝ x) :
    ∃ C : LieSubalgebra ℝ 𝔤, C ≤ F(a) ∧ IsToralLieSubalgebra C ∧
      finrank ℝ C = LieAlgebra.rank ℝ 𝔤 ∧ ∀ y : F(a), ⁅x, y⁆ = 0 → (y : 𝔤) ∈ C := by
  have hloc := eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
    I hclass μ a ha
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 (0 : F(a))) := by
    have h : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    simpa using! (h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, hrt, hne⟩ := ((ht.eventually hloc).and self_mem_nhdsWithin).exists
  have hne : t ≠ 0 := hne
  have hreg : IsRegular ℝ (t • x) := by
    rw [← realAdjointDiscriminant_ne_zero_iff, realAdjointDiscriminant_smul]
    exact mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr hne)) ((realAdjointDiscriminant_ne_zero_iff x).mpr hx)
  let b := translatedCentralizerExponential I a (t • x)
  have hb : IsHarishChandraRegular I b := hrt.mpr hreg
  have hC := (realAdjointFixedSubalgebra_cartan_of_isHarishChandraRegular I hclass μ hb).1
  refine ⟨F(b), ?_, hC, finrank_realAdjointFixedSubalgebra_of_isHarishChandraRegular I hclass μ hb,
    fun y hy => mem_fixed_translated_of_commute I a x y t hy⟩
  intro y hy
  have hxb : (x : 𝔤) ∈ F(b) := mem_fixed_translated_of_commute I a x x t (lie_self x)
  have hxy : ⁅(x : 𝔤), y⁆ = 0 := congrArg Subtype.val (hC.1 ⟨_, hxb⟩ ⟨y, hy⟩)
  have hky := groupTangentConjugation_boundarylessOneParameterSubgroup_apply_eq_self I (x : 𝔤) y t hxy
  change groupTangentConjugation I (a * boundarylessExponential I (t • ((x : 𝔤) : E))) y - y = 0 at hy
  rw [boundarylessExponential_smul_eq_time, groupTangentConjugation_mul] at hy
  change groupTangentConjugation I a
    (groupTangentConjugation I (boundarylessOneParameterSubgroup (x : 𝔤) (Multiplicative.ofAdd t)) y) - y = 0 at hy
  rw [hky] at hy
  exact hy

private theorem invariant_normalizedRegularValue_slice
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {D : Test →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D) {Θ : G → ℂ}
    (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ) (a : G) :
    IsRealAdjointFlowInvariant (fun z : F(a) =>
      normalizedRegularValue I Θ (translatedCentralizerExponential I a z)) := by
  intro b t z
  let k := boundarylessOneParameterSubgroup (b : 𝔤) (Multiplicative.ofAdd t)
  have hb : groupTangentConjugation I a (b : 𝔤) = (b : 𝔤) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp b.2)
  have hka : k * a = a * k := by
    have h := conjugation_boundarylessExponential I a (t • ((b : 𝔤) : E))
    rw [map_smul, hb, boundarylessExponential_smul_eq_time] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  let j : FixedLieAlgebraWithBasisNorm I a →L[ℝ] E :=
    (Fixed(a)).subtypeL.comp (fixedLieAlgebraNormEquiv I a).toContinuousLinearMap
  let A := t • continuousRealLieAdjoint b
  let B := t • continuousLieAdjoint (G := G) I (b : 𝔤)
  let : CompleteSpace (FixedLieAlgebraWithBasisNorm I a) := FiniteDimensional.complete ℝ _
  have hmap : j (exp A z) = exp B (j z) := by
    apply map_exp_apply_of_intertwines j A B
    intro x
    change t • ((⁅(b : 𝔤), (j x : 𝔤)⁆ : 𝔤) : E) = t • continuousLieAdjoint (G := G) I (b : 𝔤) (j x)
    rw [continuousLieAdjoint_apply]
  have hk : j (exp A z) = groupTangentConjugation I k (j z) := by
    rw [hmap, show groupTangentConjugation I k = exp B from
      groupTangentConjugation_boundarylessOneParameterSubgroup I (b : 𝔤) t]
    rfl
  have he : a * boundarylessExponential I (j (exp A z)) =
      k * (a * boundarylessExponential I (j z)) * k⁻¹ := by
    rw [hk, ← conjugation_boundarylessExponential, ← mul_assoc k a, hka]
    simp only [mul_assoc]
  change normalizedRegularValue I Θ (a * boundarylessExponential I (j (exp A z))) = _
  rw [he, normalizedRegularValue_conjugation I hclass μ hD hΘ]
  rfl

set_option maxHeartbeats 1500000 in
private theorem cartanBounds_normalizedRegularValue_slice
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {D : Test →ₗ[ℂ] ℂ} {Θ : G → ℂ} (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ)
    (a : G) (ha : Split(a)) (hb : HasToralExponentialBounds I Θ a) :
    HasRealAdjointCartanBounds (fun z : F(a) =>
      normalizedRegularValue I Θ (translatedCentralizerExponential I a z)) := by
  intro x hx
  obtain ⟨C, hCa, hC, hdim, hsub⟩ := exists_toral_fixed_of_regular_direction I hclass μ a ha x hx
  obtain ⟨M, hM, hbound⟩ := hb C hCa hC hdim
  let P : Submodule ℝ E := C.toSubmodule
  let j : FixedLieAlgebraWithBasisNorm I a →L[ℝ] E :=
    (Fixed(a)).subtypeL.comp (fixedLieAlgebraNormEquiv I a).toContinuousLinearMap
  obtain ⟨r, hr⟩ := P.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr P.subtype_injective)
  have ht : Tendsto (fun z => r (j z)) (𝓝 0) (𝓝 0) := by
    simpa using! (r.continuous_of_finiteDimensional.comp j.continuous).tendsto 0
  refine ⟨M, ?_⟩
  change ∀ᶠ y : FixedLieAlgebraWithBasisNorm I a in 𝓝 0, ⁅x, (show F(a) from y)⁆ = 0 →
    normalizedRegularValue I Θ (a * boundarylessExponential I (j y)) ≤ M
  filter_upwards [ht.eventually hbound] with y hy hxy
  have hmem : j y ∈ P := hsub y hxy
  have he : (r (j y) : E) = j y := congrArg Subtype.val (show r (j y) = (⟨j y, hmem⟩ : P) from
    LinearMap.congr_fun hr (⟨j y, hmem⟩ : P))
  rw [he] at hy
  by_cases h : IsHarishChandraRegular I (a * boundarylessExponential I (j y))
  · exact hy h
  · have hz : Θ (a * boundarylessExponential I (j y)) = 0 := hΘ.2.1 h
    rwa [normalizedRegularValue, hz, norm_zero, mul_zero]

set_option maxHeartbeats 2100000 in
/-- On a group of Harish-Chandra class, the separate toral estimates imply
one bound on all nearby regular points at a split element. -/
theorem HasToralExponentialBounds.localRegularDiscriminantBound
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {D : Test →ₗ[ℂ] ℂ} (hD : IsConjugationInvariantDistribution I D) {Θ : G → ℂ}
    (hΘ : IsSmoothHaarRepresentativeOn I μ D Reg Θ) (a : G) (ha : Split(a))
    (hb : HasToralExponentialBounds I Θ a) : HasLocalRegularDiscriminantBound I Θ a := by
  have hr : radical ℝ (F(a)) = center ℝ (F(a)) := by
    let : IsKilling ℝ (𝔤 ⧸ center ℝ 𝔤) := isKilling_centerQuotient hclass.1
    exact (hasCentralRadical_iff ℝ (F(a))).mp
      (hasCentralRadical_lieEquivFixedSubalgebra (groupTangentConjugationLieEquiv I a)
        (isCompl_adjoint_fixed I a ha))
  have hf := invariant_normalizedRegularValue_slice I hclass μ hD hΘ a
  obtain ⟨M, hM⟩ := hf.bounded_of_cartanBounds hr
    (cartanBounds_normalizedRegularValue_slice I hclass μ hΘ a ha hb)
  have hloc := eventually_isHarishChandraRegular_translatedCentralizerExponential_of_harishChandraClass
    I hclass μ a ha
  have hj : Tendsto (fixedLieAlgebraNormEquiv I a).symm (𝓝 0) (𝓝 0) := by
    simpa using (fixedLieAlgebraNormEquiv I a).symm.continuous.tendsto 0
  have hB : ∀ᶠ z : Fixed(a) in 𝓝 0, IsHarishChandraRegular I (translatedCentralizerExponential I a z) →
      normalizedRegularValue I Θ (translatedCentralizerExponential I a z) ≤ M := by
    have hM' : ∀ᶠ y : FixedLieAlgebraWithBasisNorm I a in 𝓝 0,
        IsRegular ℝ (show F(a) from y) → normalizedRegularValue I Θ
          (translatedCentralizerExponential I a y) ≤ M := hM
    filter_upwards [hj.eventually hM', hloc] with z hz hz' hreg
    exact hz (hz'.mp hreg)
  obtain ⟨e, he0, _, heq⟩ := exists_fixedExponentialConjugationPartialDiffeomorph I a ha
  let e₀ := e.toOpenPartialHomeomorph
  have hzero : e₀ 0 = a := (heq he0).symm.trans (fixedExponentialConjugationSlice_zero I a)
  have hat : a ∈ e₀.target := (congrArg (fun g => g ∈ e₀.target) hzero).mp (e₀.map_source he0)
  have ht : Tendsto e₀.symm (𝓝 a) (𝓝 0) := by
    have h := e₀.continuousAt_symm hat |>.tendsto
    have h0 : e₀.symm a = 0 := (congrArg e₀.symm hzero.symm).trans (e₀.left_inv he0)
    rwa [h0] at h
  refine ⟨M, ?_⟩
  filter_upwards [(continuous_snd.continuousAt.tendsto.comp ht).eventually hB, e₀.open_target.mem_nhds hat] with g hg hgt
  let p := e₀.symm g
  let k := boundarylessExponential (G := G) I (p.1 : E)
  let b := translatedCentralizerExponential I a p.2
  have he : k * b * k⁻¹ = g := (heq (e₀.map_target hgt)).trans (e₀.right_inv hgt)
  change IsHarishChandraRegular I g → normalizedRegularValue I Θ g ≤ M
  rw [← he, normalizedRegularValue_conjugation I hclass μ hD hΘ, IsHarishChandraRegular,
    adjointGeneralizedFixedDimension_conjugation]
  exact hg

end Langlands.Archimedean
