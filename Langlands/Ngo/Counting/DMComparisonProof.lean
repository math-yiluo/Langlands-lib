import Langlands.AlgebraicGeometry.Stacks.GeometricInertiaProof
import Langlands.Ngo.Counting.DMComparison
import Langlands.Ngo.Counting.LatticeGroupExistence.Cycles
import Langlands.Ngo.Counting.TransporterProof

/-! # Comparing fixed stack mass with the mass on geometric classes -/

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme GaloisPoint
open Langlands.GroupoidCardinality

universe u v

section Classes

variable {k : Type u} [Field k] {D : StackDiagram k} {X : Over (Spec (.of k))}
  {π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X}

/-- Isomorphic objects give the same point for any map on classes. -/
private lemma class_iso {x y : geometricFiber k D} (i : x ≅ y) :
    geometricClass k D π x = geometricClass k D π y := by
  unfold geometricClass
  rw [(classOf_eq_iff (F := D) x y).mpr ⟨i⟩]

/-- The bijection on geometric classes, expressed on objects of an equivalent category. -/
private lemma class_map (hπ : IsCoarseSpace (A := (AlgebraicSpace.schemeToSpace _).obj X) π)
    {C : Type (u+1)} [Category.{u+1} C] (e : C ≌ geometricFiber k D) :
    let c := fun x => geometricClass k D π (e.functor.obj x)
    Function.Surjective c ∧ ∀ x y, c x = c y ↔ Nonempty (x ≅ y) := by
  have hb := hπ.geometric (AlgebraicClosure k) (Spec.algebraMap k (AlgebraicClosure k))
  intro c
  constructor
  · intro p
    obtain ⟨z, hz⟩ := hb.surjective (ULift.up p)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    refine ⟨e.inverse.obj x, (class_iso (π := π) (e.counitIso.app x)).trans ?_⟩
    exact congrArg ULift.down hz
  · intro x y
    constructor
    · intro h
      have he := hb.injective (a₁ := classOf (F := D) (e.functor.obj x))
        (a₂ := classOf (F := D) (e.functor.obj y)) (ULift.ext h)
      exact ((classOf_eq_iff (F := D) _ _).mp he).map e.functor.preimageIso
    · rintro ⟨i⟩
      exact class_iso (e.functor.mapIso i)

/-- On classes, restriction along a field Frobenius power acts by the same
power of the point permutation. -/
private lemma class_frobenius [Finite k] (n : ℕ) (x : geometricFiber k D) :
    geometricClass k D π ((stackFrobenius k D n).obj x) =
      ((pointFrobenius k X : Equiv.Perm _) ^ n) (geometricClass k D π x) := by
  let f := ringTestMap k ((FiniteField.geometricFrobenius k (AlgebraicClosure k)) ^ n).toAlgHom
  have h := π.naturality_apply f.op (classOf (F := D) x)
  exact (congrArg ULift.down h).trans (LatticeQuotient.frob_iter (geometricClass k D π x) n).symm

end Classes

/-- Passing from a Deligne–Mumford stack to its coarse scheme preserves the
weighted mass of twists in each positive degree with finite coarse twists. -/
theorem dmComparison : DMComparisonStatement.{u,v} := by
  intro k _ _ D hD G X a π hπ A n _ hf
  let _ := geometricAction k G a
  let _ : IsGroupoid (geometricFiber k D) := hD.1.groupoids _
  let _ : IsGroupoid A.action.Fiber := isGroupoid_of_reflects_iso A.identify.functor
  let c := fun x => geometricClass k D π (A.identify.functor.obj x)
  obtain ⟨hs, he⟩ := class_map hπ A.identify
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let τ : Equiv.Perm _ := pointFrobenius k X
  have hF (x : A.action.Fiber) : c ((A.action.onFiber (σ ^ n) (A.frob n)).obj x) =
      (τ ^ n) (c x) :=
    (class_iso (π := π) ((A.restriction n).app x)).trans (class_frobenius n _)
  have hfin (x : A.action.Fiber) : Finite (x ⟶ x) := by
    let y := A.identify.functor.obj x
    let _ : Finite (y ⟶ y) := geometricInertia _ D hD.1 hD.2 (AlgebraicClosure k)
      (Spec.algebraMap k (AlgebraicClosure k)) y y
    exact Finite.of_injective A.identify.functor.map A.identify.functor.map_injective
  obtain ⟨h, hmass⟩ := (transporterMass _ _ (σ ^ n) (τ ^ n) (degreeAction k G a n) A.action
    (A.frob n) c hs he A.equivariant hF hfin).2 hf
  exact ⟨h, fun K _ _ χ hχ => hmass K χ (invariantPower k G χ hχ n)⟩

end Langlands.Ngo.Counting
