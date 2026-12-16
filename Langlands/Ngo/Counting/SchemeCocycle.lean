import Langlands.Ngo.Counting.GeometricStabilizer
import Langlands.Ngo.Counting.TwistedClass
import Langlands.Cohomology.Profinite.H1Torsion

/-! # Continuous cocycles of Frobenius-twisted scheme points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))

/-- The discrete geometric point module for continuous cohomology. -/
noncomputable abbrev pointModule := twistModule k (geometricPoints k G)

variable [IsSmoothRep (pointModule k G)]

/-- Continuous one-cocycles of the geometric point module. -/
noncomputable abbrev pointCocycles := cocycles (pointModule k G) 1

/-- First continuous cohomology in multiplicative notation. -/
noncomputable abbrev pointH1 := Multiplicative (cohomology (pointModule k G) 1)

/-- The value of a cocycle in the geometric point group. -/
noncomputable def cocycleValue (z : pointCocycles k G) (g : Gal(AlgebraicClosure k/k)) :
    geometricPoints k G :=
  Additive.toMul (cocycleFun (pointModule k G) z (fun _ => g))

/-- Projection of a continuous cocycle to its class. -/
noncomputable def pointClass (z : pointCocycles k G) : pointH1 k G :=
  Multiplicative.ofAdd ((cohomologyπ (pointModule k G) 1).hom z)

/-- A twisted scheme point determines a unique continuous cocycle by its
value at geometric Frobenius. Its class is invariant under arrows. -/
def SchemeCocycleStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] (a : SchemeAction G.toGrp X),
    HasQuasiCompactGeometricStabilizers k G a →
    ∃ hs : IsSmoothRep (pointModule k G),
      letI := hs
      letI := geometricAction k G a
      let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
      ∃ (z : SchemeTwists k G a → pointCocycles k G)
        (cl : Weight (SchemeTwists k G a) (pointH1 k G)),
        (∀ x t, z x = t ↔ cocycleValue k G t σ = x.back.twist) ∧
        (∀ x g, cocycleValue k G (z x) g •
          RingPoint.coefficientEquiv X g x.back.point = x.back.point) ∧
        (∀ (x y : SchemeTwists k G a) (f : x ⟶ y) g,
          let h : geometricPoints k G := f.hom
          cocycleValue k G (z y) g = h * cocycleValue k G (z x) g * (g • h)⁻¹) ∧
        ∀ x, cl.val x = pointClass k G (z x)

end Langlands.Ngo.Counting
