import Langlands.Endoscopy.LieKernel.Comparison

/-! # Finite rational orbit presentations for the kernel comparisons -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- The rational orbits of a regular geometric class, in the universe of the base field. -/
def StableRepsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : Space G), Regular G x →
      Nonempty (Orbits G (stable G K x))

/-- Every rational realization of a regular pinned parameter is regular and gives
access to a finite transversal of its entire class. -/
def ToralRepsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] (A : DiagramPinned F K) (X : ToralPoint A.datum K), ToralRegular X →
      (∀ x ∈ stableToralClass A.pin X, Regular A.group x) ∧
      ((stableToralClass A.pin X).Nonempty →
        Nonempty (Orbits A.group (stableToralClass A.pin X)))

/-- The two finite presentations used with the ordinary and nonstandard comparisons. -/
def RepresentativesStatement : Prop := StableRepsStatement.{u} ∧ ToralRepsStatement

end Langlands.Endoscopy.LieKernel
