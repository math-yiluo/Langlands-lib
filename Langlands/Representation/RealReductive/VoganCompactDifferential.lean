import Langlands.Representation.RealReductive.VoganCompactGenerators
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Compact differentials and translations by quarter turns -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCompactType
open scoped Real TensorProduct
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (μ : VoganCompactType.{u,v,w} R) (X : R.realKAlgebra)

local notation "ρ" => μ.module.groupAction
local notation "g" => R.maximalCompactOneParameter X.property

/-- Infinitesimal action of a real compact vector. -/
def compactDifferential : Module.End ℂ μ.module.Space := μ.module.lieAction (R.compactTmul 1 X)

local notation "D" => μ.compactDifferential X

theorem hasDerivAt_compactCoefficient (x : μ.module.Space) (l : Module.Dual ℂ μ.module.Space)
    (t : ℝ) : HasDerivAt (fun s => l (ρ (g s) x)) (l (ρ (g t) (D x))) t := by
  have h := μ.module.isGKModule.2.2.1 (g) (R.compactTmul 1 X)
    (R.isPairTangent_maximalCompactOneParameter X.property) x (l ∘ₗ ρ (g t))
  rw [← sub_self t] at h
  refine (h.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  have he (a b : ℝ) : g (a + b) = g a * g b := Subtype.ext (R.exp_add_smul X a b)
  simp only [LinearMap.comp_apply]
  rw [← Module.End.mul_apply, ← map_mul, ← he, add_sub_cancel]

private theorem scaled_deriv (x : μ.module.Space) (l : Module.Dual ℂ μ.module.Space)
    (a : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -a) * l (ρ (g s) x))
      (Complex.exp ((t : ℂ) * -a) * l (ρ (g t) ((D - a • 1) x))) t := by
  have he : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -a))
      (Complex.exp ((t : ℂ) * -a) * (1 * -a)) t :=
    ((hasDerivAt_id t).ofReal_comp.mul_const (-a)).cexp
  convert he.mul (μ.hasDerivAt_compactCoefficient X x l t) using 1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,map_sub,map_smul,smul_eq_mul]
  ring

theorem scaled_eq (x : μ.module.Space) (l : Module.Dual ℂ μ.module.Space)
    (a : ℂ) (hx : (D - a • 1) x = 0) (t : ℝ) :
    Complex.exp ((t : ℂ) * -a) * l (ρ (g t) x) = l x := by
  have hd (s : ℝ) := μ.scaled_deriv X x l a s
  simp only [hx,map_zero,mul_zero] at hd
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h0 : g 0 = 1 := (R.isPairTangent_maximalCompactOneParameter X.property).1
  simpa only [h0,map_one,Module.End.one_apply,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using hh

theorem action_of_eigen (x : μ.module.Space) (a : ℂ) (hx : (D - a • 1) x = 0) (t : ℝ) :
    ρ (g t) x = Complex.exp ((t : ℂ) * a) • x := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,← μ.scaled_eq X x l a hx t,
    ← mul_assoc,← Complex.exp_add, mul_neg,add_neg_cancel,Complex.exp_zero,one_mul]

private theorem no_jordan (a : ℂ) (ha : a.re = 0) (x : μ.module.Space)
    (hx : (D - a • 1) ((D - a • 1) x) = 0) : (D - a • 1) x = 0 := by
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  let F (s : ℝ) := Complex.exp ((s : ℂ) * -a) * l (ρ (g s) x)
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => F t - (t : ℂ)) 0 s := by
    have h := μ.scaled_deriv X x l a s
    rw [μ.scaled_eq X _ l a hx,hl] at h
    have h1 := h.sub (hasDerivAt_id s).ofReal_comp
    rw [Complex.ofReal_one, sub_self] at h1
    exact h1
  have he (t : ℝ) : F t - (t : ℂ) = F 0 := by
    simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  let c : C(R.maximalCompact,ℂ) := ⟨_,μ.module.isGKModule.2.1 x l⟩
  let t := ‖c‖ + ‖F 0‖ + 1
  have ht : ‖F t‖ ≤ ‖c‖ := by
    unfold F
    rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,ha,Complex.ofReal_im]
    simp only [neg_zero, mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul]
    exact c.norm_coe_le_norm (g t)
  have he' : F t - F 0 = (t : ℂ) := sub_eq_of_eq_add (by linear_combination he t)
  have hi := norm_sub_le (F t) (F 0)
  rw [he',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold t; positivity : 0 ≤ t)] at hi
  unfold t at hi
  linarith

/-- With only three frequencies the derivative is a difference of two translations. -/
theorem quarter_turn
    (hs : ∀ (a : ℂ) (x : μ.module.Space), x ≠ 0 → D x = a • x →
      a = 0 ∨ a = Complex.I ∨ a = -Complex.I) :
    D = (2 : ℂ)⁻¹ • (ρ (g (π / 2)) - ρ (g (-π / 2))) := by
  let := μ.finite
  rw [← LinearMap.eqLocus_eq_top, eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top D]
  refine iSup_le fun a x hx => ?_
  have he : (D - a • 1) x = 0 := by
    obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace D a x).mp hx
    induction n generalizing x with
    | zero =>
      rw [pow_zero,Module.End.one_apply] at hn
      rw [hn,map_zero]
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply] at hn
      have h := ih _ ((Module.End.mem_maxGenEigenspace D a _).mpr ⟨n,hn⟩) hn
      by_cases hz : (D - a • 1) x = 0
      · exact hz
      have ha : a.re = 0 := by
        rcases hs a _ hz (by simpa [sub_eq_zero] using h) with rfl|rfl|rfl <;> simp
      exact μ.no_jordan X a ha x h
  rw [LinearMap.mem_eqLocus]
  by_cases hz : x = 0
  · rw [hz,map_zero,map_zero]
  have h : D x = a • x := by simpa [sub_eq_zero] using he
  rw [h,LinearMap.smul_apply,LinearMap.sub_apply,μ.action_of_eigen X x a he,
    μ.action_of_eigen X x a he,← sub_smul,smul_smul]
  congr 1
  push_cast
  rcases hs a x hz h with rfl|rfl|rfl
  · simp
  · rw [Complex.exp_pi_div_two_mul_I,Complex.exp_neg_pi_div_two_mul_I]
    ring
  · rw [mul_neg,mul_neg,← neg_mul,← neg_mul,← neg_div,← neg_div,neg_neg,
      Complex.exp_pi_div_two_mul_I,Complex.exp_neg_pi_div_two_mul_I]
    ring

end Langlands.RealReductive.VoganCompactType

namespace Langlands.RealReductive.VoganCharacterData.IsFineCompactType
open scoped Real TensorProduct
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} {α : Module.Dual ℝ P.splitPart}
  (h : γ.IsFineCompactType Q P δ ν μ)

include h in
/-- Each reduced-root compact generator acts by a universal pair of translations. -/
theorem generator_quarter_turn (ha : P.IsReducedRoot α) (T : VoganRealRootTriple P α) :
    μ.compactDifferential T.compactGenerator = (2 : ℂ)⁻¹ •
      (μ.module.groupAction (Q.levi.group.maximalCompactOneParameter T.compactGenerator.property (π / 2)) -
       μ.module.groupAction (Q.levi.group.maximalCompactOneParameter T.compactGenerator.property (-π / 2))) := by
  apply μ.quarter_turn
  intro a x hx he
  have hi : Q.levi.group.compactTmul Complex.I T.compactGenerator =
      Complex.I • Q.levi.group.compactTmul 1 T.compactGenerator := by
    apply Subtype.ext
    change Complex.I ⊗ₜ[ℝ] (T.compactGenerator : Q.levi.group.lieAlgebra) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (T.compactGenerator : Q.levi.group.lieAlgebra))
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  have hs := h.generator_spectrum ha T (Complex.I * a) x hx (by
    rw [hi,map_smul,LinearMap.smul_apply,mul_smul,← he]; rfl)
  rcases hs with hz|hp|hm
  · exact Or.inl ((mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)
  · right; right; apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hp,mul_neg,Complex.I_mul_I,neg_neg]
  · right; left; apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hm,Complex.I_mul_I]

end Langlands.RealReductive.VoganCharacterData.IsFineCompactType
