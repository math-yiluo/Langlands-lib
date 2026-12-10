import Langlands.Representation.RealReductive.ComplexHullExponential
import Langlands.Representation.RealReductive.CompactCartanRootPlane
import Langlands.Representation.RealReductive.ReflectionCocycleRepresentative
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module

/-! # Cayley rotations of a noncompact imaginary root plane -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator Nat

namespace Langlands.RealReductive

private theorem expAd_apply_of_lie_eq_smul {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {X Y : L} {a : ℂ} (h : ⁅X, Y⁆ = a • Y) :
    expAd L X Y = Complex.exp a • Y := by
  let b := Module.finBasis ℂ L
  let e := LinearMap.toMatrixAlgEquiv b
  let D : Module.End ℂ L := LieAlgebra.ad ℂ L X
  let ev : Matrix _ _ ℂ →ₗ[ℂ] (_ → ℂ) :=
    b.equivFun.toLinearMap.comp ((LinearMap.applyₗ (R := ℂ) (M := L) (M₂ := L) Y).comp
      e.symm.toLinearMap)
  have hev (M : Matrix _ _ ℂ) : ev M = b.equivFun (e.symm M Y) := rfl
  have hpower (n : ℕ) : (D ^ n) Y = a ^ n • Y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, show D Y = a • Y from h, map_smul, ih,
        smul_smul, mul_comm a, ← pow_succ]
  have hterm (n : ℕ) :
      ev ((n !⁻¹ : ℂ) • (e D) ^ n) = ((n !⁻¹ : ℂ) • a ^ n) • b.equivFun Y := by
    rw [map_smul, hev, map_pow, AlgEquiv.symm_apply_apply, hpower, map_smul, smul_smul,
      smul_eq_mul]
  have hm := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (e D)).map
    ev.toAddMonoidHom ev.continuous_of_finiteDimensional
  change HasSum (fun n : ℕ => ev ((n !⁻¹ : ℂ) • (e D) ^ n))
    (ev (NormedSpace.exp (e D))) at hm
  simp only [hterm] at hm
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const (b.equivFun Y)
  have he := hm.unique hs
  have hmat : e (expAd L X) = NormedSpace.exp (e D) := toMatrix_expAd b X
  rw [← hmat, hev, AlgEquiv.symm_apply_apply, ← Complex.exp_eq_exp_ℂ, ← map_smul] at he
  exact b.equivFun.injective he

private theorem expAd_smul_rotation {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] {X Y Z : L} (hXY : ⁅X, Y⁆ = Z) (hXZ : ⁅X, Z⁆ = -Y) (t : ℂ) :
    expAd L (t • X) Y = Complex.cos t • Y + Complex.sin t • Z := by
  have hpos : ⁅X, Y - Complex.I • Z⁆ = Complex.I • (Y - Complex.I • Z) := by
    simp only [lie_sub, lie_smul, hXY, hXZ, smul_neg, smul_sub, smul_smul,
      Complex.I_mul_I, neg_one_smul]
    abel
  have hneg : ⁅X, Y + Complex.I • Z⁆ = -Complex.I • (Y + Complex.I • Z) := by
    rw [lie_add, lie_smul, hXY, hXZ, smul_neg, smul_add, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, add_comm]
  have hpos' : ⁅t • X, Y - Complex.I • Z⁆ = (t * Complex.I) • (Y - Complex.I • Z) := by
    rw [smul_lie, hpos, smul_smul]
  have hneg' : ⁅t • X, Y + Complex.I • Z⁆ = (-t * Complex.I) • (Y + Complex.I • Z) := by
    rw [smul_lie, hneg, smul_smul, mul_neg, neg_mul]
  calc
    expAd L (t • X) Y = (2 : ℂ)⁻¹ •
        (expAd L (t • X) (Y - Complex.I • Z) + expAd L (t • X) (Y + Complex.I • Z)) := by
      rw [← map_add, ← map_smul]
      congr 1
      module
    _ = _ := by
      rw [expAd_apply_of_lie_eq_smul hpos', expAd_apply_of_lie_eq_smul hneg',
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      match_scalars <;> first | ring1 | linear_combination -Complex.sin t * Complex.I_mul_I

namespace RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  {T : h} {U V : R.lieAlgebra}

/-- The Cayley rotations about the first vector of a noncompact imaginary root plane
are the exponentials of complex multiples of `i U` in the ambient units. -/
def noncompactRootRotation (U : R.lieAlgebra) (t : ℂ) : (ℂ ⊗[ℝ] A)ˣ :=
  R.complexExp ((t * Complex.I) ⊗ₜ[ℝ] U)

theorem noncompactRootRotation_mem_complexHull (U : R.lieAlgebra) (t : ℂ) :
    R.noncompactRootRotation U t ∈ R.complexHull :=
  R.complexExp_mem_complexHull _

theorem noncompactRootRotation_add (U : R.lieAlgebra) (s t : ℂ) :
    R.noncompactRootRotation U (s + t) =
      R.noncompactRootRotation U s * R.noncompactRootRotation U t := by
  simp only [noncompactRootRotation, add_mul, TensorProduct.add_tmul]
  apply R.complexExp_add_of_lie_eq_zero
  rw [LieAlgebra.ExtendScalars.bracket_tmul, lie_self, TensorProduct.tmul_zero]

private theorem normalizedNoncompactCartanRootPlane_brackets
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    let T₀ : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra)
    let Uᵢ : R.complexLieAlgebra := Complex.I ⊗ₜ[ℝ] U
    let Vᵢ : R.complexLieAlgebra := Complex.I ⊗ₜ[ℝ] V
    ⁅T₀, Uᵢ⁆ = -Vᵢ ∧ ⁅T₀, Vᵢ⁆ = Uᵢ ∧ ⁅Uᵢ, Vᵢ⁆ = -T₀ := by
  have hTU : ⁅(T : R.lieAlgebra), U⁆ = -V := by
    simpa [hT] using (hUV.2.2.2.1 T).1
  have hTV : ⁅(T : R.lieAlgebra), V⁆ = U := by
    simpa [hT] using (hUV.2.2.2.1 T).2
  dsimp only
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hTU, hTV, hBracket,
    Complex.I_mul_I, TensorProduct.tmul_neg, TensorProduct.neg_tmul, and_self]

/-- Rotation about `i U` fixes the kernel of the root. At the quarter-turn it sends
the normalized Cartan direction to `i V`, and at the half-turn it negates it. -/
theorem normalizedNoncompactCartanRootPlane_expAd
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra))
    (t : ℂ) (Z : h) :
    let T₀ : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra)
    let Z₀ : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
    let a : ℂ := (α Z).im
    expAd R.complexLieAlgebra (t • (Complex.I ⊗ₜ[ℝ] U)) Z₀ =
      Z₀ - a • T₀ + a • (Complex.cos t • T₀ + Complex.sin t • (Complex.I ⊗ₜ[ℝ] V)) := by
  let T₀ : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra)
  let Z₀ : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
  let Uᵢ : R.complexLieAlgebra := Complex.I ⊗ₜ[ℝ] U
  let Vᵢ : R.complexLieAlgebra := Complex.I ⊗ₜ[ℝ] V
  let a : ℂ := (α Z).im
  obtain ⟨hTU, _, hUV'⟩ := R.normalizedNoncompactCartanRootPlane_brackets hUV hT hBracket
  have hUT : ⁅Uᵢ, T₀⁆ = Vᵢ := by rw [← lie_skew, hTU, neg_neg]
  have hUZ : ⁅Uᵢ, Z₀⁆ = a • Vᵢ := by
    have hZ : ⁅U, (Z : R.lieAlgebra)⁆ = (α Z).im • V := by
      rw [← lie_skew, (hUV.2.2.2.1 Z).1, neg_smul, neg_neg]
    dsimp only [Uᵢ, Z₀, Vᵢ, a]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, hZ, TensorProduct.tmul_smul]
    exact (IsScalarTower.algebraMap_smul ℂ (α Z).im _).symm
  have hfix : ⁅t • Uᵢ, Z₀ - a • T₀⁆ = (0 : ℂ) • (Z₀ - a • T₀) := by
    rw [smul_lie t Uᵢ (Z₀ - a • T₀), lie_sub Uᵢ Z₀ (a • T₀), lie_smul a Uᵢ T₀,
      hUZ, hUT, sub_self, smul_zero, zero_smul]
  change expAd R.complexLieAlgebra (t • Uᵢ) Z₀ =
    Z₀ - a • T₀ + a • (Complex.cos t • T₀ + Complex.sin t • Vᵢ)
  calc
    _ = expAd R.complexLieAlgebra (t • Uᵢ) (Z₀ - a • T₀) +
        a • expAd R.complexLieAlgebra (t • Uᵢ) T₀ := by
      rw [← map_smul, ← map_add, sub_add_cancel]
    _ = _ := by
      rw [expAd_apply_of_lie_eq_smul hfix, Complex.exp_zero, one_smul,
        expAd_smul_rotation hUT hUV' t]

private theorem normalizedNoncompactCartanRootPlane_exp_double_turn
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    R.complexExp (((-2 * Real.pi : ℂ) * Complex.I) ⊗ₜ[ℝ] U) =
      R.complexExp ((2 * Real.pi : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra)) := by
  let T₀ : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra)
  let Uᵢ : R.complexLieAlgebra := Complex.I ⊗ₜ[ℝ] U
  let Vᵢ : R.complexLieAlgebra := Complex.I ⊗ₜ[ℝ] V
  obtain ⟨hTU, hTV, hUV'⟩ := R.normalizedNoncompactCartanRootPlane_brackets hUV hT hBracket
  have hVT : ⁅Vᵢ, T₀⁆ = -Uᵢ := by rw [← lie_skew, hTV]
  have hVU : ⁅Vᵢ, -Uᵢ⁆ = -T₀ := by rw [lie_neg Vᵢ Uᵢ, ← lie_skew, hUV', neg_neg]
  let X := (Real.pi / 2 : ℂ) • Vᵢ
  let Y := (2 * Real.pi : ℂ) • T₀
  have hXY : expAd R.complexLieAlgebra X Y = (-2 * Real.pi : ℂ) • Uᵢ := by
    dsimp only [X, Y]
    rw [map_smul, expAd_smul_rotation hVT hVU]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two, smul_neg, neg_smul, neg_mul]
  have hYX : expAd R.complexLieAlgebra Y X = X := by
    dsimp only [X, Y]
    rw [map_smul, expAd_smul_rotation hTV hTU]
    simp only [Complex.cos_two_pi, Complex.sin_two_pi, one_smul, zero_smul, add_zero, Vᵢ]
  have hcomm : R.complexExp Y * R.complexExp X = R.complexExp X * R.complexExp Y := by
    have he := R.complexExp_expAd Y X
    rw [hYX] at he
    simpa [mul_assoc] using (congrArg (· * R.complexExp Y) he).symm
  have he : R.complexExp ((-2 * Real.pi : ℂ) • Uᵢ) = R.complexExp Y := by
    rw [← hXY, R.complexExp_expAd, ← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  simpa only [Uᵢ, Y, T₀, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using he

/-- The right conjugation cocycle of the half-turn is the exponential of
`2π T`. The two rotations about `i V` and `T` identify the exponentials in the
complex hull. -/
theorem normalizedNoncompactCartanRootPlane_conjugationCocycle
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    conjugationCocycle
      (Units.map
        (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)).toMonoidHom)
      (R.noncompactRootRotation U Real.pi) =
      R.complexExp ((2 * Real.pi : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra)) := by
  let W : R.complexLieAlgebra := ((Real.pi : ℂ) * Complex.I) ⊗ₜ[ℝ] U
  change (R.complexExp W)⁻¹ *
    Units.map (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)).toMonoidHom
      (R.complexExp W) = _
  have hσ :
      Units.map (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)).toMonoidHom
        (R.complexExp W) = R.complexExp (-W) := by
    dsimp only [W]
    rw [R.complexExp_conj_tmul, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, TensorProduct.neg_tmul]
  rw [hσ, ← R.complexExp_neg, ← R.complexExp_add_of_lie_eq_zero (lie_self (-W))]
  dsimp only [W]
  rw [← TensorProduct.neg_tmul, ← TensorProduct.add_tmul,
    show -((Real.pi : ℂ) * Complex.I) + -((Real.pi : ℂ) * Complex.I) =
      (-2 * Real.pi : ℂ) * Complex.I by ring]
  exact R.normalizedNoncompactCartanRootPlane_exp_double_turn hUV hT hBracket

end RealReductiveGroup
end Langlands.RealReductive
