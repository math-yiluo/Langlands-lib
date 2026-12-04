import Langlands.Shimura.PEL.RegularHodgeReal
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Conjugation of the regular Hodge determinant -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Shimura.RegularHodge

variable {B : Type*} [Ring B] [Algebra ℝ B] (h : ℂ →ₐ[ℝ] B)

/-- Conjugate the complex structure on the fixed real regular module. -/
def conjugateHom : ℂ →ₐ[ℝ] B := h.comp Complex.conjAe.toAlgHom

@[simp] theorem conjugateHom_I : conjugateHom h Complex.I = -h Complex.I := by
  change h (star Complex.I) = _
  rw [Complex.star_def, Complex.conj_I, map_neg]

@[simp] theorem conjugateHom_conjugateHom : conjugateHom (conjugateHom h) = h := by
  apply AlgHom.ext
  intro z
  change h (star (star z)) = h z
  rw [star_star]

/-- The two Hodge summands have the same underlying real regular module. -/
def conjugateHodgeRealEquiv : submodule h ≃ₗ[ℝ] submodule (conjugateHom h) :=
  (realHodgeEquiv h).symm.trans (realHodgeEquiv (conjugateHom h))

private theorem conjugateHodgeRealEquiv_I (x : submodule h) :
    conjugateHodgeRealEquiv h (Complex.I • x) = (-Complex.I) • conjugateHodgeRealEquiv h x := by
  obtain ⟨y, rfl⟩ := (realHodgeEquiv h).surjective x
  let k := conjugateHom h
  have hy : y * h Complex.I = -(y * k Complex.I) := by
    change y * h Complex.I = -(y * conjugateHom h Complex.I)
    rw [conjugateHom_I, mul_neg, neg_neg]
  change realHodgeEquiv k ((realHodgeEquiv h).symm (Complex.I • realHodgeEquiv h y)) =
    (-Complex.I) • realHodgeEquiv k ((realHodgeEquiv h).symm (realHodgeEquiv h y))
  rw [← realHodgeEquiv_I, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    hy, map_neg, realHodgeEquiv_I]
  exact (neg_smul _ _).symm

/-- Real transport between the two summands is semilinear for complex
conjugation. -/
theorem conjugateHodgeRealEquiv_smul (z : ℂ) (x : submodule h) :
    conjugateHodgeRealEquiv h (z • x) = star z • conjugateHodgeRealEquiv h x := by
  have hz : star z = (z.re : ℂ) + (z.im : ℂ) * (-Complex.I) := by
    calc
      star z = star ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := congrArg star (Complex.re_add_im z).symm
      _ = _ := by
        change (starRingEnd ℂ) ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = _
        rw [map_add, map_mul]
        rw [Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  conv_lhs => rw [← Complex.re_add_im z]
  rw [hz, add_smul, mul_smul, add_smul, mul_smul, map_add]
  change conjugateHodgeRealEquiv h (z.re • x) +
      conjugateHodgeRealEquiv h (z.im • (Complex.I • x)) =
    z.re • conjugateHodgeRealEquiv h x + z.im • ((-Complex.I) • conjugateHodgeRealEquiv h x)
  rw [map_smul, map_smul, conjugateHodgeRealEquiv_I]

/-- The real left action is the same on the conjugated Hodge summand. -/
theorem conjugateHodgeRealEquiv_left (a : B) (x : submodule h) :
    conjugateHodgeRealEquiv h (leftAction h ((1 : ℂ) ⊗ₜ[ℝ] a) x) =
      leftAction (conjugateHom h) ((1 : ℂ) ⊗ₜ[ℝ] a) (conjugateHodgeRealEquiv h x) := by
  obtain ⟨y, rfl⟩ := (realHodgeEquiv h).surjective x
  rw [← realHodgeEquiv_left h]
  change realHodgeEquiv (conjugateHom h) ((realHodgeEquiv h).symm (realHodgeEquiv h (a * y))) =
    leftAction (conjugateHom h) ((1 : ℂ) ⊗ₜ[ℝ] a)
      (realHodgeEquiv (conjugateHom h) ((realHodgeEquiv h).symm (realHodgeEquiv h y)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, realHodgeEquiv_left]

/-- Conjugating the right complex structure conjugates the characteristic
polynomial of left multiplication by an actual real algebra element. -/
theorem charpoly_conjugateHom [Module.Finite ℝ B] (a : B) :
    charpoly (conjugateHom h) ((1 : ℂ) ⊗ₜ[ℝ] a) =
      (charpoly h ((1 : ℂ) ⊗ₜ[ℝ] a)).map Complex.conjAe.toRingHom := by
  classical
  let V := submodule h
  let W := submodule (conjugateHom h)
  let e := conjugateHodgeRealEquiv h
  let f := leftAction h ((1 : ℂ) ⊗ₜ[ℝ] a)
  let g := leftAction (conjugateHom h) ((1 : ℂ) ⊗ₜ[ℝ] a)
  let b := Module.finBasis ℂ V
  let γ : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv
  have hli : LinearIndependent ℂ (e ∘ b) :=
    b.linearIndependent.map_of_surjective_injective γ e.toLinearMap.toAddMonoidHom
      γ.surjective (fun x hx => e.map_eq_zero_iff.mp hx) (conjugateHodgeRealEquiv_smul h)
  have hs : Submodule.span ℂ (Set.range (e ∘ b)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← b.sum_repr y, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [conjugateHodgeRealEquiv_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b' : Module.Basis _ ℂ W := Module.Basis.mk hli hs.ge
  have hb (j) : b' j = e (b j) := by simp [b']
  have hm : LinearMap.toMatrix b' b' g = (LinearMap.toMatrix b b f).map γ := by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    have hj : g (b' j) = ∑ k, γ (b.repr (f (b j)) k) • b' k := by
      rw [hb]
      rw [← conjugateHodgeRealEquiv_left h a]
      change e (f (b j)) = _
      conv_lhs => rw [← b.sum_repr (f (b j))]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hb]
      exact conjugateHodgeRealEquiv_smul h _ _
    rw [hj, b'.repr_sum_self]
  change g.charpoly = f.charpoly.map γ.toRingHom
  rw [← LinearMap.charpoly_toMatrix g b', ← LinearMap.charpoly_toMatrix f b, hm]
  exact Matrix.charpoly_map _ γ.toRingHom

end Langlands.Shimura.RegularHodge
