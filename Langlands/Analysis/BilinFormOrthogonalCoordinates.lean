import Langlands.Analysis.BilinFormLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The quadratic operator in orthogonal product coordinates -/

set_option autoImplicit false

noncomputable section

open Module

namespace Langlands.Analysis

variable {V W E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In product coordinates, add the quadratic operators on the two coordinate
sections through the point. -/
def bilinFormProductLaplacian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (B₁ : LinearMap.BilinForm ℝ V) (h₁ : B₁.Nondegenerate) (b₁ : Basis ι ℝ V)
    (B₂ : LinearMap.BilinForm ℝ W) (h₂ : B₂.Nondegenerate) (b₂ : Basis κ ℝ W)
    (f : V × W → F) (x : V × W) : F :=
  bilinFormLaplacian B₁ h₁ b₁ (fun v => f (v, x.2)) x.1 +
    bilinFormLaplacian B₂ h₂ b₂ (fun w => f (x.1, w)) x.2

theorem nondegenerate_first_of_orthogonalCoordinates
    (e : (V × W) ≃ₗ[ℝ] E) (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate)
    (B₁ : LinearMap.BilinForm ℝ V) (B₂ : LinearMap.BilinForm ℝ W)
    (h : ∀ x y, B (e x) (e y) = B₁ x.1 y.1 + B₂ x.2 y.2) : B₁.Nondegenerate := by
  constructor
  · intro v hv
    have he := hB.1 (e (v, 0)) (fun y => by
      obtain ⟨y, rfl⟩ := e.surjective y
      simp [h, hv])
    exact congrArg Prod.fst (e.injective (he.trans (map_zero e).symm))
  · intro v hv
    have he := hB.2 (e (v, 0)) (fun x => by
      obtain ⟨x, rfl⟩ := e.surjective x
      simp [h, hv])
    exact congrArg Prod.fst (e.injective (he.trans (map_zero e).symm))

private theorem iteratedFDeriv_two_comp_affine {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : U →L[ℝ] E) (c : E) {f : E → F} (hf : ContDiff ℝ 2 f)
    (x u v : U) :
    iteratedFDeriv ℝ 2 (fun t => f (L t + c)) x (Fin.snoc (fun _ : Fin 1 => u) v) =
      iteratedFDeriv ℝ 2 f (L x + c) (Fin.snoc (fun _ : Fin 1 => L u) (L v)) := by
  change iteratedFDeriv ℝ 2 ((fun t => f (t + c)) ∘ L) x
    (Fin.snoc (fun _ : Fin 1 => u) v) = _
  have hs : ContDiff ℝ 2 (fun t : E => f (t + c)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [L.iteratedFDeriv_comp_right hs x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun _ => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]

/-- A nondegenerate form that is block diagonal in linear coordinates has
the sum of the two section operators as its Hessian contraction. -/
theorem bilinFormLaplacian_eq_orthogonalCoordinates {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : (V × W) ≃L[ℝ] E) (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate)
    (B₁ : LinearMap.BilinForm ℝ V) (h₁ : B₁.Nondegenerate) (b₁ : Basis ι ℝ V)
    (B₂ : LinearMap.BilinForm ℝ W) (h₂ : B₂.Nondegenerate) (b₂ : Basis κ ℝ W)
    (h : ∀ x y, B (e x) (e y) = B₁ x.1 y.1 + B₂ x.2 y.2)
    {f : E → F} (hf : ContDiff ℝ 2 f) (x : V × W) :
    bilinFormLaplacian B hB ((b₁.prod b₂).map e.toLinearEquiv) f (e x) =
      bilinFormProductLaplacian B₁ h₁ b₁ B₂ h₂ b₂ (f ∘ e) x := by
  let b := (b₁.prod b₂).map e.toLinearEquiv
  let d := ((B₁.dualBasis h₁ b₁).prod (B₂.dualBasis h₂ b₂)).map e.toLinearEquiv
  have hd : (B.dualBasis hB b : ι ⊕ κ → E) = d := by
    apply (B.dualBasis_eq_iff hB b d).mpr
    rintro (i | i) (j | j) <;>
      simp [b, d, h, Basis.prod_apply, B₁.apply_dualBasis_left h₁ b₁,
        B₂.apply_dualBasis_left h₂ b₂]
  let j₁ := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ V W)
  let j₂ := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ V W)
  have hj₁ (v : V) : f (e (v, x.2)) = f (j₁ v + e (0, x.2)) := by
    change f (e (v, x.2)) = f (e (v, 0) + e (0, x.2))
    rw [← map_add]
    simp
  have hj₂ (w : W) : f (e (x.1, w)) = f (j₂ w + e (x.1, 0)) := by
    change f (e (x.1, w)) = f (e (0, w) + e (x.1, 0))
    rw [← map_add]
    simp
  have hleft (i : ι) :
      iteratedFDeriv ℝ 2 f (e x) (Fin.snoc (fun _ : Fin 1 => d (Sum.inl i)) (b (Sum.inl i))) =
        iteratedFDeriv ℝ 2 (fun v => f (e (v, x.2))) x.1
          (Fin.snoc (fun _ : Fin 1 => B₁.dualBasis h₁ b₁ i) (b₁ i)) := by
    rw [funext hj₁, iteratedFDeriv_two_comp_affine j₁ _ hf]
    simp [b, d, j₁, Basis.prod_apply, ← map_add]
  have hright (i : κ) :
      iteratedFDeriv ℝ 2 f (e x) (Fin.snoc (fun _ : Fin 1 => d (Sum.inr i)) (b (Sum.inr i))) =
        iteratedFDeriv ℝ 2 (fun w => f (e (x.1, w))) x.2
          (Fin.snoc (fun _ : Fin 1 => B₂.dualBasis h₂ b₂ i) (b₂ i)) := by
    rw [funext hj₂, iteratedFDeriv_two_comp_affine j₂ _ hf]
    simp [b, d, j₂, Basis.prod_apply, ← map_add]
  change bilinFormLaplacian B hB b f (e x) = _
  simp only [bilinFormProductLaplacian, bilinFormLaplacian, hd, Fintype.sum_sum_type, hleft, hright,
    Function.comp_apply]

end Langlands.Analysis
