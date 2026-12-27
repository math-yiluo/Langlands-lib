import Langlands.LinearAlgebra.ComplexOrthogonalConnected
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Instances.Matrix

/-! # The identity component of the complex orthogonal matrix group -/

noncomputable section
set_option autoImplicit false
open Matrix

namespace Langlands.QuadraticForm

variable {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

def matrixIsometries : Set (Matrix n n ℂ) := {A | Aᵀ * J * A = J}

def properMatrices : Set (Matrix n n ℂ) := {A | A ∈ matrixIsometries J ∧ A.det = 1}

theorem one_mem_matrixIsometries : 1 ∈ matrixIsometries J := by
  change (1 : Matrix n n ℂ)ᵀ * J * 1 = J
  simp

private theorem matrix_polar (hs : J.IsSymm) (x y : n → ℂ) :
    J.toBilin'.toQuadraticMap.polarBilin x y = 2 * J.toBilin' x y := by
  rw [QuadraticMap.polarBilin_apply_apply,LinearMap.BilinMap.polar_toQuadraticMap]
  rw [(Matrix.isSymm_toBilin'_iff_isSymm.mpr hs).eq y x,two_mul]

private theorem matrix_regular (hs : J.IsSymm) (hd : J.det ≠ 0) :
    J.toBilin'.toQuadraticMap.polarBilin.Nondegenerate := by
  have h := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hd
  constructor
  · intro x hx
    apply h.1 x
    intro y
    simpa only [matrix_polar J hs,mul_eq_zero,OfNat.ofNat_ne_zero,false_or] using hx y
  · intro y hy
    apply h.2 y
    intro x
    simpa only [matrix_polar J hs,mul_eq_zero,OfNat.ofNat_ne_zero,false_or] using hy x

private theorem matrix_preserves_iff (hs : J.IsSymm) (A : Matrix n n ℂ) :
    A ∈ matrixIsometries J ↔
      ∀ x, J.toBilin'.toQuadraticMap (A.toLin' x) = J.toBilin'.toQuadraticMap x := by
  have he : A ∈ matrixIsometries J ↔ J.toBilin'.comp A.toLin' A.toLin' = J.toBilin' := by
    rw [Matrix.toBilin'_comp,Matrix.toBilin'.injective.eq_iff]
    rfl
  rw [he]
  constructor
  · intro h x
    exact congrArg (fun B : LinearMap.BilinForm ℂ (n → ℂ) => B x x) h
  · intro h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have hp : J.toBilin'.toQuadraticMap.polarBilin (A.toLin' x) (A.toLin' y) =
        J.toBilin'.toQuadraticMap.polarBilin x y := by
      simp only [QuadraticMap.polarBilin_apply_apply,QuadraticMap.polar,← map_add,h]
    rw [matrix_polar J hs,matrix_polar J hs] at hp
    exact mul_left_cancel₀ two_ne_zero hp

private theorem matrix_to_isometry (hs : J.IsSymm) (hd : J.det ≠ 0) {A : Matrix n n ℂ}
    (ha : A ∈ matrixIsometries J) :
    ∃ g : J.toBilin'.toQuadraticMap.IsometryEquiv J.toBilin'.toQuadraticMap,
      g.toLinearEquiv.toLinearMap = A.toLin' := by
  have hn : A.det ≠ 0 := by
    intro hz
    have h : (Aᵀ * J * A).det = J.det := congrArg Matrix.det ha
    simp [det_mul,hz,hd.symm] at h
  have hi : Function.Injective A.toLin' := Matrix.mulVec_injective_of_det_ne_zero hn
  let e := LinearEquiv.ofBijective A.toLin' ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨⟨e,(matrix_preserves_iff J hs A).mp ha⟩,rfl⟩

private def columns (f : (n → ℂ) → n → ℂ) : Matrix n n ℂ :=
  Matrix.of (fun i j => f (Pi.single j 1) i)

private theorem columns_mulVec (A : Matrix n n ℂ) : columns A.mulVec = A := by
  exact LinearMap.toMatrix'_toLin' A

private theorem columns_image (hs : J.IsSymm) (hd : J.det ≠ 0) :
    columns '' properActions J.toBilin'.toQuadraticMap = properMatrices J := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨⟨g,hg⟩,rfl⟩,rfl⟩
    let f := g.toLinearEquiv.toLinearMap
    change f.toMatrix' ∈ properMatrices J
    constructor
    · rw [matrix_preserves_iff J hs,Matrix.toLin'_toMatrix']
      exact g.map_app
    · rw [LinearMap.det_toMatrix']
      exact hg
  · intro A hA
    obtain ⟨g,hg⟩ := matrix_to_isometry J hs hd hA.1
    refine ⟨A.mulVec,⟨⟨g,?_⟩,?_⟩,columns_mulVec A⟩
    · rw [hg,LinearMap.det_toLin',hA.2]
    · change (fun x => g.toLinearEquiv.toLinearMap x) = A.mulVec
      rw [hg]
      rfl

theorem component_matrixIsometries (hs : J.IsSymm) (hd : J.det ≠ 0) :
    connectedComponentIn (matrixIsometries J) 1 = properMatrices J := by
  let Q := J.toBilin'.toQuadraticMap
  have hc : connectedComponentIn (actions Q) id = properActions Q :=
    complexOrthogonalConnected _ Q (matrix_regular J hs hd)
  apply Set.Subset.antisymm
  · have hmap : Set.MapsTo Matrix.mulVec (matrixIsometries J) (actions Q) := by
      intro A hA
      obtain ⟨g,hg⟩ := matrix_to_isometry J hs hd hA
      refine ⟨g,?_⟩
      change (fun x => g.toLinearEquiv.toLinearMap x) = A.mulVec
      rw [hg]
      rfl
    have hcont : Continuous (Matrix.mulVec : Matrix n n ℂ → (n → ℂ) → n → ℂ) :=
      continuous_pi fun _ => continuous_id.matrix_mulVec continuous_const
    intro A hA
    have hm := connectedComponentIn_mono _ (Set.mapsTo_iff_image_subset.mp hmap)
      (hcont.continuousOn.mapsTo_connectedComponentIn (one_mem_matrixIsometries J) hA)
    have h1 : (1 : Matrix n n ℂ).mulVec = id := funext fun x => one_mulVec x
    rw [h1,hc] at hm
    rw [← columns_image J hs hd]
    exact ⟨_,hm,columns_mulVec A⟩
  · have hp : IsPreconnected (properMatrices J) := by
      rw [← columns_image J hs hd,← hc]
      have hcont : Continuous (columns (n := n)) :=
        continuous_matrix fun i j => (continuous_apply i).comp (continuous_apply (Pi.single j 1))
      exact isPreconnected_connectedComponentIn.image _ hcont.continuousOn
    exact hp.subset_connectedComponentIn ⟨one_mem_matrixIsometries J,det_one⟩ (fun _ h => h.1)

end Langlands.QuadraticForm
