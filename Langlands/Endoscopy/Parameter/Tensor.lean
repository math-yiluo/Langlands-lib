import Langlands.Endoscopy.Parameter.Diagonal
import Langlands.Weil.Local.BlockSumParameter
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Tensor products of local GL parameters -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix Polynomial LocalKind
open scoped Kronecker

variable {m n : ℕ}

/-- Kronecker product with lexicographic indexing by `Fin (m * n)`. -/
def tensorMatrix (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℂ :=
  reindexAlgEquiv ℂ ℂ finProdFinEquiv (X ⊗ₖ Y)

theorem tensorMatrix_mul (X X' : Matrix (Fin m) (Fin m) ℂ)
    (Y Y' : Matrix (Fin n) (Fin n) ℂ) :
    tensorMatrix (X * X') (Y * Y') = tensorMatrix X Y * tensorMatrix X' Y' := by
  unfold tensorMatrix
  rw [mul_kronecker_mul, map_mul]

theorem tensorMatrix_one : tensorMatrix (1 : Matrix (Fin m) (Fin m) ℂ)
    (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  unfold tensorMatrix
  rw [one_kronecker_one, map_one]

/-- Tensor the two standard representations. -/
def tensorGL : ComplexGL m × ComplexGL n →* ComplexGL (m * n) where
  toFun z := ⟨tensorMatrix z.1.val z.2.val, tensorMatrix z.1.inv z.2.inv,
    by rw [← tensorMatrix_mul, Units.val_inv, Units.val_inv, tensorMatrix_one],
    by rw [← tensorMatrix_mul, Units.inv_val, Units.inv_val, tensorMatrix_one]⟩
  map_one' := Units.ext tensorMatrix_one
  map_mul' x y := Units.ext (tensorMatrix_mul _ _ _ _)

theorem tensorGL_apply (X : ComplexGL m) (Y : ComplexGL n) (i j : Fin (m*n)) :
    (tensorGL (X,Y)).val i j =
      X.val (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      Y.val (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := rfl

theorem continuous_tensorMatrix : Continuous (fun z : Matrix (Fin m) (Fin m) ℂ ×
    Matrix (Fin n) (Fin n) ℂ => tensorMatrix z.1 z.2) := by
  apply continuous_matrix
  intro i j
  change Continuous fun z : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin n) (Fin n) ℂ =>
    z.1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      z.2 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
  fun_prop

theorem continuous_tensorGL : Continuous (tensorGL (m := m) (n := n)) := by
  apply Units.continuous_iff.mpr
  exact ⟨continuous_tensorMatrix.comp ((Units.continuous_val.comp continuous_fst).prodMk
      (Units.continuous_val.comp continuous_snd)),
    continuous_tensorMatrix.comp ((Units.continuous_coe_inv.comp continuous_fst).prodMk
      (Units.continuous_coe_inv.comp continuous_snd))⟩

theorem semisimple_tensorMatrix {X : Matrix (Fin m) (Fin m) ℂ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : Module.End.IsSemisimple (toLin' X)) (hY : Module.End.IsSemisimple (toLin' Y)) :
    Module.End.IsSemisimple (toLin' (tensorMatrix X Y)) := by
  let b := Pi.basisFun ℂ (Fin m)
  let c := Pi.basisFun ℂ (Fin n)
  let e := (LinearMap.toMatrixAlgEquiv (b.tensorProduct c)).trans
    ((reindexAlgEquiv ℂ ℂ finProdFinEquiv).trans toLinAlgEquiv')
  have h : Module.End.IsSemisimple (toLin (b.tensorProduct c) (b.tensorProduct c) (X ⊗ₖ Y)) := by
    rw [toLin_kronecker]
    exact BlockSumParameter.isSemisimple_tensorMap hX hY
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree
  let f := toLin (b.tensorProduct c) (b.tensorProduct c) (X ⊗ₖ Y)
  have he : e.toAlgHom f = toLin' (tensorMatrix X Y) := by
    change toLin' ((reindexAlgEquiv ℂ ℂ finProdFinEquiv)
      (LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c) f)) = _
    unfold f
    rw [LinearMap.toMatrix_toLin]
    rfl
  change aeval (toLin' (tensorMatrix X Y)) (minpoly ℂ f) = 0
  rw [← he, aeval_algHom_apply]
  exact (congrArg e.toAlgHom (minpoly.aeval ℂ f)).trans (map_zero _)

variable {W : Type*} [Group W] [TopologicalSpace W] {k : LocalKind}

omit [Group W] [TopologicalSpace W] in
theorem boundedOnWeil_tensor {r : W → ComplexGL m} {s : W → ComplexGL n}
    (hr : BoundedOnWeil r) (hs : BoundedOnWeil s) :
    BoundedOnWeil (fun w => tensorGL (r w, s w)) := by
  have hc := (IsCompact.prod hr hs).image continuous_tensorGL
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro _ ⟨w,rfl⟩
  exact ⟨(r w,s w), ⟨subset_closure ⟨w,rfl⟩, subset_closure ⟨w,rfl⟩⟩, rfl⟩

/-- Tensor product on a common Langlands group. -/
def tensorL (φ : LRep k W m) (χ : LRep k W n) : LRep k W (m * n) := by
  refine ⟨tensorGL.comp (φ.val.prod χ.val), fun w =>
    semisimple_tensorMatrix (φ.property.1 w) (χ.property.1 w),
    continuous_tensorGL.comp (φ.property.2.1.prodMk χ.property.2.1), ?_⟩
  intro i j
  obtain ⟨p,hp⟩ := φ.property.2.2 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
  obtain ⟨q,hq⟩ := χ.property.2.2 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
  refine ⟨p * q, fun d => ?_⟩
  rw [map_mul, ← hp, ← hq]
  rfl

/-- Tensor product on a common Arthur group. -/
def tensorA (A : ARep k W m) (B : ARep k W n) : ARep k W (m * n) := by
  refine ⟨tensorGL.comp (A.val.prod B.val), ⟨fun w =>
    semisimple_tensorMatrix (A.property.1.1 w) (B.property.1.1 w),
    continuous_tensorGL.comp (A.property.1.2.1.prodMk B.property.1.2.1), ?_⟩,
    boundedOnWeil_tensor A.property.2 B.property.2⟩
  intro i j
  obtain ⟨p,hp⟩ := A.property.1.2.2 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
  obtain ⟨q,hq⟩ := B.property.1.2.2 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
  refine ⟨p * q, fun d a => ?_⟩
  rw [map_mul, ← hp, ← hq]
  rfl

theorem tensorL_tempered {φ : LRep k W m} {χ : LRep k W n}
    (hφ : TemperedL φ) (hχ : TemperedL χ) : TemperedL (tensorL φ χ) :=
  boundedOnWeil_tensor hφ hχ

theorem tensorA_tempered {A : ARep k W m} {B : ARep k W n}
    (hA : TemperedA A) (hB : TemperedA B) : TemperedA (tensorA A B) := by
  intro a
  change tensorGL (A.val (1,a), B.val (1,a)) = 1
  rw [hA a, hB a]
  exact map_one tensorGL

theorem tensorGL_intertwine {x x' g : ComplexGL m} {y y' h : ComplexGL n}
    (hx : g * x = x' * g) (hy : h * y = y' * h) :
    tensorGL (g,h) * tensorGL (x,y) = tensorGL (x',y') * tensorGL (g,h) := by
  rw [← map_mul, ← map_mul]
  exact congrArg tensorGL (Prod.ext hx hy)

def tensorLClass : LClass k W m → LClass k W n → LClass k W (m*n) :=
  Quotient.map₂ tensorL (by
    rintro _ _ ⟨g,hg⟩ _ _ ⟨h,hh⟩
    exact ⟨tensorGL (g,h), fun x => tensorGL_intertwine (hg x) (hh x)⟩)

def tensorAClass : AClass k W m → AClass k W n → AClass k W (m*n) :=
  Quotient.map₂ tensorA (by
    rintro _ _ ⟨g,hg⟩ _ _ ⟨h,hh⟩
    exact ⟨tensorGL (g,h), fun x => tensorGL_intertwine (hg x) (hh x)⟩)

theorem associatedHom_tensorA [IsTopologicalGroup W] (ν : WeilNorm W)
    (A : ARep k W m) (B : ARep k W n) :
    associatedHom ν (tensorA A B).val =
      tensorGL.comp ((associatedHom ν A.val).prod (associatedHom ν B.val)) := rfl

variable (A : ARep nonarchimedean W m) (B : ARep nonarchimedean W n)

theorem diagonalL_tensorA : diagonalL (tensorA A B) = tensorL (diagonalL A) (diagonalL B) := rfl

theorem swapRep_tensorA : swapRep (tensorA A B) = tensorA (swapRep A) (swapRep B) := rfl

theorem diagonalWeil_tensorA [IsTopologicalGroup W] (ν : WeilNorm W) :
    diagonalWeil (tensorA A B) ν = tensorGL.comp ((diagonalWeil A ν).prod (diagonalWeil B ν)) := rfl

end Langlands.Endoscopy.Parameter
