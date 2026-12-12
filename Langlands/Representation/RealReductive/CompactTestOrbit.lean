import Langlands.Representation.RealReductive.CompactCasimirTestCovariance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Finite compact orbit spans of smooth test functions -/

noncomputable section

open Filter Function Langlands.LinearLieGroup Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "D" => R.smoothTestFunctions

/-- The span of the left and right compact translates of a smooth test function. -/
def compactTestOrbitSpan (f : D) : Submodule ℂ D :=
  Submodule.span ℂ (range fun p : K × K =>
    R.leftTranslateSmoothTest (p.1 : G) (R.rightTranslateTest (p.2 : G) f))

theorem mem_compactTestOrbitSpan (f : D) : f ∈ R.compactTestOrbitSpan f := by
  apply Submodule.subset_span
  refine ⟨(1, 1), Subtype.ext (funext fun x => ?_)⟩
  simp only [leftTranslateSmoothTest_apply, rightTranslateTest_apply, Subgroup.coe_one, inv_one,
    one_mul, mul_one]

theorem leftTranslate_mem_compactTestOrbitSpan (k : K) {f x : D}
    (hx : x ∈ R.compactTestOrbitSpan f) :
    R.leftTranslateSmoothTest (k : G) x ∈ R.compactTestOrbitSpan f := by
  let T := (R.leftTranslateSmoothTest (k : G)).toLinearMap
  suffices h : R.compactTestOrbitSpan f ≤ (R.compactTestOrbitSpan f).comap T from h hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨(k * a, b), Subtype.ext (funext fun x => ?_)⟩
  simp [T, Subgroup.coe_mul, mul_inv_rev, mul_assoc]

theorem rightTranslate_mem_compactTestOrbitSpan (k : K) {f x : D}
    (hx : x ∈ R.compactTestOrbitSpan f) :
    R.rightTranslateTest (k : G) x ∈ R.compactTestOrbitSpan f := by
  let T := R.rightTranslateTest (k : G)
  suffices h : R.compactTestOrbitSpan f ≤ (R.compactTestOrbitSpan f).comap T from h hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨(a, k * b), Subtype.ext (funext fun x => ?_)⟩
  simp [T, Subgroup.coe_mul, mul_assoc]

theorem finiteDimensional_compactTestOrbitSpan (f : D)
    (hf : (f : G → ℂ) ∈ R.biKFiniteTestFunctions) :
    FiniteDimensional ℂ (R.compactTestOrbitSpan f) := by
  obtain ⟨_, W, hW, htranslate⟩ := hf
  let : FiniteDimensional ℂ W := (Submodule.fg_iff_finiteDimensional W).1 hW
  have hle : R.compactTestOrbitSpan f ≤ W.comap (D).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change (R.leftTranslateSmoothTest (a : G) (R.rightTranslateTest (b : G) f) : G → ℂ) ∈ W
    exact htranslate (a⁻¹, b)
  let T : R.compactTestOrbitSpan f →ₗ[ℂ] W :=
    ((D).subtype.comp (R.compactTestOrbitSpan f).subtype).codRestrict W fun x => hle x.2
  exact FiniteDimensional.of_injective T (fun x y h => Subtype.ext (Subtype.ext
    (congrArg (fun w : W => (w : G → ℂ)) h)))

theorem mem_biKFiniteTestFunctions_of_mem_compactTestOrbitSpan {f x : D}
    [FiniteDimensional ℂ (R.compactTestOrbitSpan f)] (hx : x ∈ R.compactTestOrbitSpan f) :
    (x : G → ℂ) ∈ R.biKFiniteTestFunctions := by
  refine ⟨x.2, (R.compactTestOrbitSpan f).map (D).subtype, ?_, ?_⟩
  · exact ((Submodule.fg_iff_finiteDimensional _).2 inferInstance).map _
  · rintro ⟨a, b⟩
    refine ⟨R.leftTranslateSmoothTest (a⁻¹ : K) (R.rightTranslateTest (b : G) x),
      R.leftTranslate_mem_compactTestOrbitSpan a⁻¹ (R.rightTranslate_mem_compactTestOrbitSpan b hx), ?_⟩
    funext y
    simp

theorem invariantTestDerivative_mem_compactTestOrbitSpan {Y : R.lieAlgebra}
    (hY : Y ∈ R.realKAlgebra) {f x : D} [FiniteDimensional ℂ (R.compactTestOrbitSpan f)]
    (hx : x ∈ R.compactTestOrbitSpan f) :
    R.invariantTestDerivative Y x ∈ R.compactTestOrbitSpan f := by
  let W := (R.compactTestOrbitSpan f).map (D).subtype
  have hclosed : IsClosed (W : Set (G → ℂ)) := Submodule.closed_of_finiteDimensional W
  let γ (t : ℝ) : K := ⟨R.exp (t • Y), R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t hY)⟩
  let F (t : ℝ) : G → ℂ := R.rightTranslateTest (γ t : G) x
  have hF (t : ℝ) : F t ∈ W :=
    ⟨R.rightTranslateTest (γ t : G) x, R.rightTranslate_mem_compactTestOrbitSpan (γ t) hx, rfl⟩
  have hlim : Tendsto (slope F 0) (𝓝[≠] (0 : ℝ)) (𝓝 (R.invariantTestDerivative Y x : G → ℂ)) := by
    refine tendsto_pi_nhds.2 fun g => ?_
    exact (R.hasDerivAt_mul_exp_invariantTestDerivative Y x g).tendsto_slope
  have hmem : (R.invariantTestDerivative Y x : G → ℂ) ∈ W := by
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun t => ?_)
    change (t - 0)⁻¹ • (F t - F 0) ∈ W
    rw [← Complex.coe_smul]
    exact W.smul_mem _ (W.sub_mem (hF t) (hF 0))
  obtain ⟨w, hw, hw'⟩ := hmem
  have he : w = R.invariantTestDerivative Y x := Subtype.ext hw'
  exact he ▸ hw

namespace CasimirForm

variable {R} (B : R.CasimirForm)

theorem compactCasimirTestAction_mem_compactTestOrbitSpan
    {f x : D} [FiniteDimensional ℂ (R.compactTestOrbitSpan f)]
    (hx : x ∈ R.compactTestOrbitSpan f) :
    B.compactCasimirTestAction x ∈ R.compactTestOrbitSpan f := by
  rw [B.compactCasimirTestAction_apply]
  exact Submodule.sum_mem _ fun i _ =>
    R.invariantTestDerivative_mem_compactTestOrbitSpan (B.compactBasis i).2
      (R.invariantTestDerivative_mem_compactTestOrbitSpan (B.compactBasis i).2 hx)

theorem tsupport_subset_cartanTube_of_mem_compactTestOrbitSpan {r : ℝ} (hr : 0 ≤ r)
    {f x : D} (hf : tsupport (f : G → ℂ) ⊆ R.cartanTube B r)
    (hx : x ∈ R.compactTestOrbitSpan f) :
    tsupport (x : G → ℂ) ⊆ R.cartanTube B r := by
  let := R.t2Space
  apply closure_minimal _ (B.isCompact_cartanTube r).isClosed
  intro y hy
  by_contra hn
  let eval : D →ₗ[ℂ] ℂ := (LinearMap.proj y).comp (D).subtype
  have hle : R.compactTestOrbitSpan f ≤ eval.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change (f : G → ℂ) ((a : G)⁻¹ * y * (b : G)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hab
    have hrad : B.cartanRadius ((a : G)⁻¹ * y * (b : G)) = B.cartanRadius y := by
      rw [cartanRadius, cartanRadius, B.cartanRadiusSq_mul_compact,
        ← Subgroup.coe_inv, B.cartanRadiusSq_compact_mul]
    apply hn
    exact (B.mem_cartanTube_iff_cartanRadius_le y hr).2
      (hrad ▸ (B.mem_cartanTube_iff_cartanRadius_le _ hr).1 (hf hab))
  exact hy (hle hx)

end CasimirForm

end Langlands.RealReductive.RealReductiveGroup
