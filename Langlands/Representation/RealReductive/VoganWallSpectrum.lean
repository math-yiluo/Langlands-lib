import Langlands.Representation.RealReductive.VoganWallKernel
import Langlands.Representation.RealReductive.VoganCorootSigns

/-! # Integral spectrum of a normalized compact generator -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open scoped TensorProduct Real
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganRealRootTriple
variable {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α)
  {μ : VoganCompactType.{u,v,w} R}

/-- The one-parameter compact rotation of the normalized triple. -/
def compactRotation : ℝ → R.maximalCompact := R.maximalCompactOneParameter D.compactGenerator.property

theorem compactRotation_period : D.compactRotation (2 * π) = 1 := by
  have h (a b : ℝ) : D.compactRotation (a+b) = D.compactRotation a * D.compactRotation b :=
    Subtype.ext (R.exp_add_smul D.compactGenerator a b)
  rw [show 2 * π = (π / 2 + π / 2) + (π / 2 + π / 2) from by ring,h,h,← pow_two,← pow_two]
  apply Subtype.ext
  change ((D.reflection.val : G) ^ 2) ^ 2 = 1
  rw [D.reflection_sq]
  exact congrArg Subtype.val D.sign_sq

private theorem imaginary_action : μ.module.lieAction (R.compactTmul Complex.I D.compactGenerator) =
    Complex.I • μ.compactDifferential D.compactGenerator := by
  have h : R.compactTmul Complex.I D.compactGenerator = Complex.I • R.compactTmul 1 D.compactGenerator := by
    apply Subtype.ext
    change Complex.I ⊗ₜ[ℝ] D.compactGenerator.val = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] D.compactGenerator.val)
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [h,map_smul]; rfl

theorem integral_eigenvalue {x : μ.module.Space} (hx : x ≠ 0) {a : ℂ}
    (he : μ.module.lieAction (R.compactTmul Complex.I D.compactGenerator) x = a • x) :
    ∃ n : ℤ, a = (n : ℂ) := by
  rw [D.imaginary_action,LinearMap.smul_apply] at he
  have h : (μ.compactDifferential D.compactGenerator - (-Complex.I * a) • 1) x = 0 := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,mul_smul,← he,smul_smul,
      neg_mul,Complex.I_mul_I,neg_neg,one_smul,sub_self]
  have hh := μ.action_of_eigen D.compactGenerator x _ h (2 * π)
  change μ.module.groupAction (D.compactRotation _) x = _ at hh
  rw [D.compactRotation_period,map_one,Module.End.one_apply] at hh
  have h1 := smul_left_injective ℂ hx (hh.symm.trans (one_smul ℂ x).symm)
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h1
  refine ⟨-n,?_⟩
  push_cast at hn ⊢
  apply mul_right_cancel₀ (show (2 * (π : ℂ) * Complex.I) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (two_ne_zero' ℂ) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  linear_combination -hn

/-- The grading bound restricts the spectrum at every reduced root. -/
theorem spectrum_of_grading (hp : P.IsMinimal) (ha : P.IsReducedRoot α)
    (hm : μ.MeetsGradingBound.{0,0}) (a : ℂ) (x : μ.module.Space) (hx : x ≠ 0)
    (he : μ.module.lieAction (R.compactTmul Complex.I D.compactGenerator) x = a • x) :
    a = 0 ∨ a = 1 ∨ a = -1 := by
  by_cases hf : P.HasCompactFixedVector α
  · have hb := D.eigen_re_bound hp ha hf hm hx he
    obtain ⟨n,rfl⟩ := D.integral_eigenvalue hx he
    rw [Complex.intCast_re] at hb
    have hn : |n| ≤ 1 := by exact_mod_cast hb
    obtain ⟨hl,hu⟩ := abs_le.mp hn
    rcases (show n = 0 ∨ n = 1 ∨ n = -1 from by omega) with h|h|h <;> simp [h]
  · have hz := ParabolicPair.differential_zero_of_no_fixed hp ha hf hm D.compactGenerator
      D.compactGenerator_commute (D.compactGenerator_mem_derived ha.1.1)
    rw [D.imaginary_action,hz,smul_zero,LinearMap.zero_apply] at he
    exact Or.inl ((smul_eq_zero.mp he.symm).resolve_right hx)

end VoganRealRootTriple

namespace VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group}

theorem fine_of_fixed_lift (h : γ.HasThetaStableData Q P δ ν)
    (hl : ∀ α, P.IsReducedRoot α → P.HasCompactFixedVector α → Q.HasRealRootLift γ.cartan P α)
    (hm : μ.MeetsGradingBound.{0,0}) : γ.IsFineCompactType Q P δ ν μ := by
  refine ⟨h,fun α ha => ⟨fun _ => ⟨⟨P.rootTriple h.isMinimal ha.1⟩,fun D =>
    D.spectrum_of_grading h.isMinimal ha hm⟩,fun hn => ?_⟩⟩
  exact ParabolicPair.differential_zero_of_no_fixed h.isMinimal ha (mt (hl α ha) hn) hm

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
