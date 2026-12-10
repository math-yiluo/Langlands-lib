import Langlands.Analysis.SeveralComplex.RectangleMatrixSplitting
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Topology.Sheaves.LocalPredicate

/-! # Evaluation of analytic ring sections in coordinates -/

open CategoryTheory Opposite Set TopologicalSpace Topology
open scoped Matrix.Norms.Operator

namespace Langlands.Cohomology

/-- In an open embedding into affine complex space, the sections of the ring
sheaf identify with scalar analytic functions on the images of opens. -/
structure AnalyticSectionCoordinates {X : TopCat.{0}} (O : X.Sheaf CommRingCat.{0})
    {ι : Type} [Fintype ι] (e : X → ι → ℂ) where
  isOpenEmbedding : IsOpenEmbedding e
  eval (U : Opens X) : O.obj.obj (op U) →+* (U → ℂ)
  eval_injective (U : Opens X) : Function.Injective (eval U)
  eval_res {U V : Opens X} (h : V ≤ U) (s : O.obj.obj (op U)) (x : V) :
    eval V (O.obj.map (homOfLE h).op s) x = eval U s ⟨x, h x.2⟩
  exists_analytic {U : Opens X} (s : O.obj.obj (op U)) :
    ∃ f : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ f (e '' (U : Set X)) ∧
      ∀ x : U, f (e x) = eval U s x
  exists_section {U : Opens X} {f : (ι → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (e '' (U : Set X))) :
    ∃ s : O.obj.obj (op U), ∀ x : U, eval U s x = f (e x)

namespace AnalyticSectionCoordinates

variable {X : TopCat.{0}} {O : X.Sheaf CommRingCat.{0}} {ι : Type} [Fintype ι]
  {e : X → ι → ℂ} (C : AnalyticSectionCoordinates O e)

/-- Evaluate a ring section at a point of its open. -/
def atPoint {U : Opens X} (x : U) : O.obj.obj (op U) →+* ℂ :=
  (Pi.evalRingHom (fun _ : U => ℂ) x).comp (C.eval U)

private noncomputable def constantSection (U : Opens X) (z : ℂ) : O.obj.obj (op U) :=
  (C.exists_section (U := U) (f := fun _ => z) analyticOnNhd_const).choose

private theorem eval_constantSection (U : Opens X) (z : ℂ) (x : U) :
    C.eval U (C.constantSection U z) x = z :=
  (C.exists_section (U := U) (f := fun _ => z) analyticOnNhd_const).choose_spec x

/-- The inclusion of the constant scalars into the ring of analytic sections. -/
noncomputable def ofComplex (U : Opens X) : ℂ →+* O.obj.obj (op U) where
  toFun := C.constantSection U
  map_one' := C.eval_injective U (funext fun x => by
    rw [C.eval_constantSection, map_one]
    rfl)
  map_mul' z w := C.eval_injective U (funext fun x => by
    rw [C.eval_constantSection, map_mul, Pi.mul_apply, C.eval_constantSection, C.eval_constantSection])
  map_zero' := C.eval_injective U (funext fun x => by
    rw [C.eval_constantSection, map_zero]
    rfl)
  map_add' z w := C.eval_injective U (funext fun x => by
    rw [C.eval_constantSection, map_add, Pi.add_apply, C.eval_constantSection, C.eval_constantSection])

@[simp] theorem eval_ofComplex (U : Opens X) (z : ℂ) (x : U) :
    C.eval U (C.ofComplex U z) x = z :=
  C.eval_constantSection U z x

/-- Restriction carries a constant section to the same constant. -/
theorem res_ofComplex {U V : Opens X} (h : V ⟶ U) (z : ℂ) :
    O.obj.map h.op (C.ofComplex U z) = C.ofComplex V z := by
  apply C.eval_injective V
  funext x
  have hr := C.eval_res h.le (C.ofComplex U z) x
  have he : homOfLE h.le = h := Subsingleton.elim _ _
  rw [he, C.eval_ofComplex] at hr
  exact hr.trans (C.eval_ofComplex V z x).symm

/-- Open restriction preserves the analytic description of sections in coordinates. -/
def restrict (G : Opens X) :
    AnalyticSectionCoordinates (X := TopCat.of G) (G.sheafRestrict.obj O) (fun x : G => e x) where
  isOpenEmbedding := C.isOpenEmbedding.comp G.isOpenEmbedding'
  eval U := (RingHom.pi fun x : U =>
    Pi.evalRingHom (fun _ : G.isOpenEmbedding.functor.obj U => ℂ) ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩).comp
    (C.eval (G.isOpenEmbedding.functor.obj U))
  eval_injective U s t h := by
    apply C.eval_injective (G.isOpenEmbedding.functor.obj U)
    funext x
    obtain ⟨y, hy, he⟩ := x.2
    exact (congrArg (C.eval (G.isOpenEmbedding.functor.obj U) s) (Subtype.ext he)).symm.trans
      ((congrFun h ⟨y, hy⟩).trans
        (congrArg (C.eval (G.isOpenEmbedding.functor.obj U) t) (Subtype.ext he)))
  eval_res {U V} h s x :=
    C.eval_res (leOfHom (G.isOpenEmbedding.functor.map (homOfLE h))) s
      ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  exists_analytic {U} s := by
    obtain ⟨f, hf, he⟩ := C.exists_analytic (U := G.isOpenEmbedding.functor.obj U) s
    refine ⟨f, hf.mono ?_, fun x => he ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
  exists_section {U} {f} hf := by
    have hf' : AnalyticOnNhd ℂ f (e '' (G.isOpenEmbedding.functor.obj U : Set X)) := by
      apply hf.mono
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    obtain ⟨s, hs⟩ := C.exists_section hf'
    exact ⟨s, fun x => hs ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩⟩

theorem matrix_ext {U : Opens X} {m n : Type} {A B : Matrix m n (O.obj.obj (op U))}
    (h : ∀ x : U, A.map (C.atPoint x) = B.map (C.atPoint x)) : A = B := by
  ext i j
  exact C.eval_injective U (funext fun x => congrFun (congrFun (h x) i) j)

theorem exists_analyticMatrix {U : Opens X} {m n : Type}
    (A : Matrix m n (O.obj.obj (op U))) :
    ∃ f : (ι → ℂ) → Matrix m n ℂ, (∀ i j, AnalyticOnNhd ℂ (fun p => f p i j) (e '' (U : Set X))) ∧
      ∀ x : U, f (e x) = A.map (C.atPoint x) := by
  choose f hf he using fun (i : m) (j : n) => C.exists_analytic (A i j)
  exact ⟨fun p i j => f i j p, hf, fun x => Matrix.ext fun i j => he i j x⟩

theorem exists_matrix {U : Opens X} {m n : Type} {f : (ι → ℂ) → Matrix m n ℂ}
    (hf : ∀ i j, AnalyticOnNhd ℂ (fun p => f p i j) (e '' (U : Set X))) :
    ∃ A : Matrix m n (O.obj.obj (op U)), ∀ x : U, A.map (C.atPoint x) = f (e x) := by
  choose s hs using fun (i : m) (j : n) => C.exists_section (hf i j)
  exact ⟨s, fun x => Matrix.ext fun i j => hs i j x⟩

/-- A pointwise invertible analytic matrix gives a unit in the matrix ring
of sections, by taking the analytic inverse on the same open. -/
theorem exists_isUnit_matrix {U : Opens X} {m : Type} [Fintype m] [DecidableEq m]
    {f : (ι → ℂ) → Matrix m m ℂ}
    (hf : ∀ i j, AnalyticOnNhd ℂ (fun p => f p i j) (e '' (U : Set X)))
    (hu : ∀ x : U, IsUnit (f (e x))) :
    ∃ A : Matrix m m (O.obj.obj (op U)), IsUnit A ∧ ∀ x : U, A.map (C.atPoint x) = f (e x) := by
  let g (p : ι → ℂ) := Ring.inverse (f p)
  have hg : AnalyticOnNhd ℂ g (e '' (U : Set X)) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact (analyticOnNhd_inverse _ (hu ⟨x, hx⟩)).comp
      ((Langlands.Analysis.SeveralComplex.analyticOnNhd_matrix_iff.mpr hf) _ ⟨x, hx, rfl⟩)
  obtain ⟨A, hA⟩ := C.exists_matrix hf
  obtain ⟨B, hB⟩ := C.exists_matrix (Langlands.Analysis.SeveralComplex.analyticOnNhd_matrix_iff.mp hg)
  refine ⟨A, IsUnit.of_mul_eq_one B ?_, hA⟩
  apply C.matrix_ext
  intro x
  change (C.atPoint x).mapMatrix (A * B) = (C.atPoint x).mapMatrix 1
  rw [map_mul, map_one]
  change A.map (C.atPoint x) * B.map (C.atPoint x) = 1
  rw [hA, hB]
  exact Ring.mul_inverse_cancel _ (hu x)

end AnalyticSectionCoordinates

end Langlands.Cohomology
