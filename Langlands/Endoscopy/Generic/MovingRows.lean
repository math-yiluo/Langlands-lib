import Langlands.Endoscopy.LieKernel.Analysis

/-! # Local constancy on continuously varying transversals -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u o

/-- The kernel comparison forces the individual factors to be locally
constant wherever the two first-slot transversals move continuously. -/
def MovingRowsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
    P.IsKernel → Q.IsKernel → OrdinaryComparison K D P Q →
    (∀ y x, D.image y x → Regular G x ∧ Regular H y) →
    (∀ y ∈ D.rows, ∀ v ∈ LieKernel.stable H K y, Regular H v) →
    ∀ {Ω : Type o} [TopologicalSpace Ω] (y : Ω → Space H) {n m : ℕ}
      (X : Fin n → Ω → Space G) (Y : Fin m → Ω → Space H),
      (∀ w, y w ∈ D.rows) → (∀ i, Continuous (X i)) → (∀ j, Continuous (Y j)) →
      (∀ w, LieOrbitRepresentatives (rationalPoints G) {x | D.image (y w) x} (fun i => X i w)) →
      (∀ w, LieOrbitRepresentatives (rationalPoints H) (LieKernel.stable H K (y w)) (fun j => Y j w)) →
      ∀ i, IsLocallyConstant (fun w => D.Δ (y w) (X i w))

end Langlands.Endoscopy.Generic
