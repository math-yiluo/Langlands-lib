import Langlands.AbelianScheme.PicardOpenSubgroup
import Langlands.AbelianScheme.SemistableCurve
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceBaseChange

/-! # The closed diagonal of the semistable Picard identity component -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace

/-- In every smooth field representation, the restricted subfunctor consists of the
scheme maps into the connected component through the rational unit. -/
def IsPicardFibreIdentity {X S : Scheme.{u}} (f : X ⟶ S)
    (A : Subfunctor (picardFunctor f).obj) : Prop :=
  ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ S)
    (Q : Over (Spec (.of K)))
    (r : ((restrictPresheaf t).obj (picardFunctor f).obj).RepresentableBy Q),
    Smooth Q.hom →
    ∀ (V : Over (Spec (.of K))) (v : V ⟶ Q),
      r.homEquiv v ∈ A.obj (op ((Over.map t).obj V)) ↔
        Set.range v.left ⊆ connectedComponent
          ((r.homEquiv.symm (1 : (picardFunctorGrp f).obj (op ((Over.map t).obj
            (Over.mk (𝟙 (Spec (.of K)))))))).left (IsLocalRing.closedPoint K))

/-- The open fibrewise identity component of a semistable Picard functor over a
discrete valuation ring has closed diagonal. -/
def SemistablePicardZeroSeparatedStatement : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of V)), IsSemistableCurve f →
    ∀ A : Subfunctor (picardFunctor f).obj,
      IsOpenImmersion A.ι → IsPicardFibreIdentity f A →
      _root_.Langlands.AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion (diag A.toFunctor)

end Langlands.AbelianScheme
