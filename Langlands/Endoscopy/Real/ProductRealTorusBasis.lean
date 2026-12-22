import Langlands.Endoscopy.Real.ProductRealTorusLift
import Langlands.Endoscopy.Real.RealTorusStatement

/-! # Plane coordinates of the even-dimensional standard torus lift -/

noncomputable section
set_option autoImplicit false
open scoped Matrix Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean _root_.Matrix

namespace Blocks

/-- Each block acts on its own coordinates under any enumeration. -/
theorem matrix_mulVec {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} {N : ℕ}
    (e : Fin N ≃ Σ i, Fin (d i)) (B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (v : Fin N → ℂ) (i : I) (a : Fin (d i)) :
    (matrix e B *ᵥ v) (e.symm ⟨i,a⟩) = (B i *ᵥ fun b => v (e.symm ⟨i,b⟩)) a := by
  simp only [matrix, mulVec, dotProduct]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp only [submatrix_apply, Equiv.apply_symm_apply, blockDiagonal'_apply_eq]
  · intro j _ hji
    simp [blockDiagonal'_apply_ne _ _ _ hji.symm]
  · simp

end Blocks

namespace Cartan.TorusCocycle

open EvenOrthogonal (Half)

variable {s : Shape} {m : ℕ}

/-- Collect the two entries on each plane and undo the plane basis. -/
def planeProjection (i : Index s) : (Fin s.NO → ℂ) →ₗ[ℂ] ℂ × ℂ :=
  (Module.Basis.finTwoProd ℂ).equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun a : Fin 2 => LinearMap.proj ((order s).symm ⟨.inl i,a⟩))

/-- In even dimension the plane projections are a full coordinate system. -/
def evenBasis (hn : s.NO = 2 * (m + 1)) (E : Half m ≃ Index s) :
    (Fin s.NO → ℂ) ≃ₗ[ℂ] (Half m → ℂ × ℂ) := by
  refine (LinearMap.pi fun i => planeProjection (E i)).linearEquivOfInjective ?_ ?_
  · intro v w hv
    funext t
    obtain ⟨⟨i,a⟩,rfl⟩ := (order s).symm.surjective t
    rcases i with i | i
    · obtain ⟨j,rfl⟩ := E.surjective i
      have h : planeProjection (E j) v = planeProjection (E j) w := congrFun hv j
      exact congrFun ((Module.Basis.finTwoProd ℂ).equivFun.symm.injective h) a
    · have := i.isLt
      omega
  · simp [Module.finrank_pi_fintype, Module.finrank_prod, Half, hn, mul_comm]

theorem planeProjection_action (c : TorusCocycle s) (w : RealWeil) (v : Fin s.NO → ℂ)
    (i : Index s) :
    planeProjection i ((c.lift.val w).val *ᵥ v) =
      twoDimensionalAction (c.corrected i).res w (planeProjection i v) := by
  let B := Module.Basis.finTwoProd ℂ
  let u : Fin 2 → ℂ := fun a => v ((order s).symm ⟨.inl i,a⟩)
  rw [c.assembled]
  change B.equivFun.symm (fun a : Fin 2 =>
      (Blocks.matrix (order s) (fun j => ((c.block j).val w).val) *ᵥ v)
        ((order s).symm ⟨.inl i,a⟩)) = _
  refine (congrArg B.equivFun.symm (show _ =
    (RealPlane.gl (c.corrected i).res w).val *ᵥ u from funext fun a =>
      Blocks.matrix_mulVec (order s) (fun j => ((c.block j).val w).val) v (.inl i) a)).trans ?_
  change _ = twoDimensionalAction (c.corrected i).res w (B.equivFun.symm u)
  rw [RealPlane.gl_apply]
  have he := LinearMap.toMatrix_mulVec_repr B B (twoDimensionalAction (c.corrected i).res w)
    (B.equivFun.symm u)
  change _ *ᵥ B.equivFun (B.equivFun.symm u) = B.equivFun _ at he
  rw [LinearEquiv.apply_symm_apply] at he
  rw [he, LinearEquiv.symm_apply_apply]

/-- Write the stable list of weights, including the final zero, in the selected order. -/
def stableExponent (E : Half m ≃ Index s) (k : Fin m → ℕ) (i : Index s) : ℤ :=
  stableWeight k (E.symm i)

variable (hn : s.NO = 2 * (m + 1)) (E : Half m ≃ Index s)

theorem stable_res (k : Fin m → ℕ) (i : Half m) :
    ((ofWeights (stableExponent E k)).corrected (E i)).res = planeCharacter (stableWeight k i) := by
  ext z
  rw [corrected_ofWeights, stableExponent, Equiv.symm_apply_apply, zpow_natCast, map_pow]
  rfl

include hn in
theorem evenBasis_action (k : Fin m → ℕ) (w : RealWeil) (v : Fin s.NO → ℂ) (i : Half m) :
    evenBasis hn E (((ofWeights (stableExponent E k)).lift.val w).val *ᵥ v) i =
      twoDimensionalAction (planeCharacter (stableWeight k i)) w (evenBasis hn E v i) := by
  change planeProjection (E i) _ = _
  rw [planeProjection_action, stable_res]
  rfl

end Cartan.TorusCocycle

end Langlands.Endoscopy.Real.ProductGlobalization
