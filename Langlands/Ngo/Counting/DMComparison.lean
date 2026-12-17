import Langlands.Ngo.Counting.Transporter
import Langlands.Ngo.Counting.DegreeTwists
import Langlands.AlgebraicGeometry.Stacks.GeometricInertia
import Langlands.AlgebraicGeometry.Stacks.CoarseSpace

/-! # Fixed transporters over a coarse scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Endofunctor AlgebraicGeometry Opposite
open scoped CategoryTheory.Bicategory CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme GaloisPoint
open Langlands.GroupoidCardinality

universe u v

/-- A diagram of categories on the big site of a field. -/
abbrev StackDiagram (k : Type u) [Field k] :=
  LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u+1,u+1}

variable (k : Type u) [Field k] [Finite k] (D : StackDiagram k)

/-- The geometric fibre of the diagram of categories. -/
abbrev geometricFiber := D.obj (.mk (op (ringTest k (AlgebraicClosure k))))

/-- Restriction by the `n`-th power of geometric Frobenius on coefficients. -/
def stackFrobenius (n : ℕ) : geometricFiber k D ⥤ geometricFiber k D :=
  (D.map (ringTestMap k
    ((FiniteField.geometricFrobenius k (AlgebraicClosure k)) ^ n).toAlgHom).op.toLoc).toFunctor

variable (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))}
  (a : SchemeAction G.toGrp X)
  (π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X)

/-- Evaluate the map to a scheme on a geometric object. -/
def geometricClass (x : geometricFiber k D) : RingPoint k X (AlgebraicClosure k) :=
  (π.app (op (ringTest k (AlgebraicClosure k))) (classOf (F := D) x)).down

/-- Geometric action on a stack fibre inducing the specified action on the
scheme. The descent isomorphisms refer to restriction in the stack. -/
structure GeometricStackAction where
  action : WeakAction.{u,u+1,u+1} (geometricPoints k G)
  identify : CategoryTheory.Equivalence action.Fiber (geometricFiber k D)
  equivariant : letI := geometricAction k G a
    ∀ p x, geometricClass k D π (identify.functor.obj ((action.translate p).obj x)) =
      p • geometricClass k D π (identify.functor.obj x)
  frob : ∀ n : ℕ, action.Equivariant (geometricFrobeniusOnPoints k G.toGrp ^ n)
  restriction : ∀ n : ℕ,
    action.onFiber _ (frob n) ⋙ identify.functor ≅ identify.functor ⋙ stackFrobenius k D n

/-- An invariant geometric character stays invariant over every finite extension. -/
theorem invariantPower {K : Type v} [Field K] (χ : geometricPoints k G →* Kˣ)
    (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)
    (n : ℕ) (p : geometricPoints k G) :
    χ ((geometricFrobeniusOnPoints k G.toGrp ^ n) p) = χ p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', MulAut.mul_apply, hχ, ih]

namespace GeometricStackAction

variable {k D G a π} (A : GeometricStackAction k D G a π)

/-- Twisted objects with all inner arrows, in degree `n`. -/
abbrev Twists (n : ℕ) := IsoAlgebra (A.action.frobenius _ (A.frob n))

/-- Evaluate the given character on the label of a structure isomorphism. -/
def weight {K : Type v} [Field K] (χ : geometricPoints k G →* Kˣ)
    (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)
    (n : ℕ) : Weight (A.Twists n) K :=
  A.action.weight _ (A.frob n) χ (invariantPower k G χ hχ n)

end GeometricStackAction

/-- Deligne–Mumford hypothesis with quasi-compact diagonal. -/
def IsDMWithQuasiCompactDiagonal : Prop :=
  IsDeligneMumford D ∧
    ∀ (T : Over (Spec (.of k))) (x y : D.obj (.mk (op T))),
      ∃ B : AlgebraicSpace T.left, Nonempty (B.presheaf ≅ diagonalFiber D x y) ∧
        AlgebraicSpace.IsQuasiCompactMorphism (AlgebraicSpace.structuralMorphism B)

/-- Passage from the twisted stack groupoid to its coarse scheme
preserves the mass for every invariant character and every positive degree. -/
def DMComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (D : StackDiagram k), IsDMWithQuasiCompactDiagonal k D →
    ∀ (G : CommGroupScheme (Spec (.of k))) (X : Over (Spec (.of k)))
      (a : SchemeAction G.toGrp X) (π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X),
      IsCoarseSpace (A := (AlgebraicSpace.schemeToSpace _).obj X) π →
      ∀ (A : GeometricStackAction k D G a π) (n : ℕ), 0 < n →
        ∀ (hf : IsFinite (DegreeTwists k G a n)),
          ∃ h : IsFinite (A.Twists n),
            ∀ (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k G →* Kˣ)
              (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p),
              letI := geometricAction k G a
              let σ := geometricFrobeniusOnPoints k G.toGrp
              let τ : Equiv.Perm _ := pointFrobenius k X
              weightedCard h (A.weight χ hχ n) =
                weightedCard hf (twistWeight (σ ^ n) (τ ^ n) (degreeAction k G a n) χ
                  (invariantPower k G χ hχ n))

end Langlands.Ngo.Counting
