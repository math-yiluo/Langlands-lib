import Langlands.Representation.RealReductive.GradedParabolicLie
import Langlands.Representation.RealReductive.Vogan.CompactGeneratorCentralizer
import Langlands.Representation.RealReductive.CartanRootComplexConjugation
import Langlands.Representation.RealReductive.CartanRootMultiplicity

/-! # The real normalizer of a compact grading parabolic -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Module

namespace Langlands.RealReductive.RealReductiveGroup

open RealGrading
open private complexLieConj complexLieConj_lie complexLieConj_smul complexLieConj_tmul
  complexLieConj_complexAdjoint from Langlands.Representation.RealReductive.CartanRootComplexConjugation

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G) (Z : R.realKAlgebra)

/-- The nonnegative subalgebra of the adjoint action of `iZ`. -/
def compactGradingParabolic : LieSubalgebra ℂ R.complexLieAlgebra :=
  nonnegativeLie (Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra))

local notation "T" => (Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra))
local notation "D" => LieAlgebra.ad ℂ R.complexLieAlgebra (T)
local notation "N" => R.complexLieNormalizer (R.compactGradingParabolic Z)

private theorem conj_grading_lie (X : R.complexLieAlgebra) :
    complexLieConj R ⁅T, X⁆ = ⁅-(T), complexLieConj R X⁆ := by
  have he : T = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hs (A B : R.complexLieAlgebra) : ⁅Complex.I • A, B⁆ = Complex.I • ⁅A, B⁆ :=
    smul_lie Complex.I A B
  rw [he, hs, complexLieConj_smul, Complex.conj_I, complexLieConj_lie, neg_lie, hs, neg_smul]

private theorem conj_mem_opposite {X : R.complexLieAlgebra}
    (hx : X ∈ R.compactGradingParabolic Z) : complexLieConj R X ∈ nonnegativeLie (-(T)) := by
  change X ∈ nonnegativePart (D) at hx
  unfold nonnegativePart at hx
  induction hx using Submodule.iSup_induction' with
  | mem c X hx =>
    change complexLieConj R X ∈ nonnegativePart _
    apply Submodule.mem_iSup_of_mem c
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx ⊢
    rw [← R.conj_grading_lie, hx, complexLieConj_smul, Complex.conj_ofReal]
  | zero => rw [map_zero]; exact LieSubalgebra.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact LieSubalgebra.add_mem _ ha hb

theorem compactGrading_commute (g : N) : ⁅T, R.complexAdjoint (g : G) (T)⁆ = 0 := by
  have hx := (g.property (T)).mpr (mem_nonnegativeLie_self (T))
  have hy := R.conj_mem_opposite Z hx
  rw [complexLieConj_complexAdjoint, complexLieConj_tmul, Complex.conj_I, TensorProduct.neg_tmul,
    map_neg] at hy
  replace hy := (nonnegativeLie (-(T))).neg_mem hy
  rw [neg_neg] at hy
  apply Submodule.disjoint_def.mp (disjoint_positivePart_nonnegativePart_neg (T)) _
    (ad_mem_positivePart hx)
  have hm : T ∈ nonnegativeLie (-(T)) := by
    simpa using (nonnegativeLie (-(T))).neg_mem (mem_nonnegativeLie_self (-(T)))
  exact (nonnegativeLie (-(T))).lie_mem hm hy

private theorem compactGrading_commute_pair (g h : N) :
    ⁅R.complexAdjoint (g : G) (T), R.complexAdjoint (h : G) (T)⁆ = 0 := by
  have hh := congrArg (R.complexAdjoint (g : G)) (R.compactGrading_commute Z (g⁻¹ * h))
  rw [LieEquiv.map_lie, ← lieEquiv_mul_apply, ← map_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    mul_inv_cancel_left, map_zero] at hh
  exact hh

variable (hR : R.IsInnerType) (hspan : (⨆ c : ℝ, Module.End.eigenspace
    (LieAlgebra.ad ℂ R.complexLieAlgebra (Complex.I ⊗ₜ[ℝ] (Z : R.lieAlgebra))) (c : ℂ)) = ⊤)

include hR hspan in
theorem compactGrading_fixed (g : N) : R.complexAdjoint (g : G) (T) = T := by
  let a := R.complexAdjoint (g : G)
  have hcomm (n m : ℕ) : ⁅(a ^ n) (T), (a ^ m) (T)⁆ = 0 := by
    simpa only [a, Subgroup.coe_pow, map_pow] using R.compactGrading_commute_pair Z (g ^ n) (g ^ m)
  have hg (x : R.complexLieAlgebra) : a x ∈ nonnegativePart (D) ↔ x ∈ nonnegativePart (D) :=
    g.property x
  obtain ⟨S, b, w, hb, hc, hk⟩ := RealGrading.exists_invariant (T) a hspan hcomm hg
  have hu := mem_gradedAdjointSubgroup R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm
    («T» := S) (b := b) (w := w) hb (hR (g : G)) (LinearMap.ext hc)
  exact apply_eq_self_of_mem_closure (fun Y => ⁅S, Y⁆ = 0) (Z := T)
    (fun Y hy => by rw [← lie_skew, hk Y hy, neg_zero]) hu

include hR hspan in
/-- In inner type the real normalizer of the nonnegative algebra is the
centralizer of the compact generator, when its grading spans the full algebra. -/
theorem compactGrading_normalizer_eq : N = R.compactGeneratorCentralizer Z := by
  ext g
  rw [R.mem_compactGeneratorCentralizer, ← R.adjoint_eq_self_iff_commute g (Z : R.lieAlgebra)]
  constructor
  · intro hg
    have h := R.compactGrading_fixed Z hR hspan ⟨g, hg⟩
    change R.complexAdjoint g (T) = T at h
    rw [complexAdjoint_tmul] at h
    have he := congrArg (R.complexLieAlgebraCoefficient Complex.imLm) h
    rw [complexLieAlgebraCoefficient_tmul, complexLieAlgebraCoefficient_tmul,
      show Complex.imLm Complex.I = 1 from rfl, one_smul, one_smul] at he
    exact he
  · intro hg X
    refine map_mem_nonnegativeLie_iff (T) (R.complexAdjoint g) ?_ X
    rw [complexAdjoint_tmul, hg]

end Langlands.RealReductive.RealReductiveGroup
