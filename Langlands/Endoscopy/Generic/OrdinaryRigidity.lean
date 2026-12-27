import Langlands.Endoscopy.LieKernel.Analysis

/-! # Recovery of ordinary transfer coefficients from the kernel comparison -/

namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances
universe u

/-- Stably conjugate rows give identical weighted orbital functionals for all
transversals. Each source orbit occurs on both rows, with the same coefficient
at all representatives belonging to the indicated fibres. -/
def OrdinaryRigidityStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
    P.IsKernel → OrdinaryComparison K D P Q →
    (∀ y ∈ D.rows, ∀ x, D.image y x → Regular G x) →
    ∀ y ∈ D.rows, ∀ y' ∈ D.rows, y' ∈ LieKernel.stable H K y →
      (∀ (X : Orbits G {x | D.image y x}) (X' : Orbits G {x | D.image y' x})
          (f : SchwartzBruhat (Space G)),
        (∑ i, D.Δ y (X.point i) * P.J (X.point i) f) =
          ∑ j, D.Δ y' (X'.point j) * P.J (X'.point j) f) ∧
      (∀ x, D.image y x → (∃ g : rationalPoints G, D.image y' (g • x)) ∧
        ∀ g : rationalPoints G, D.image y' (g • x) → D.Δ y' (g • x) = D.Δ y x)

end Langlands.Endoscopy.Generic
