import Langlands.Endoscopy.Generic.OrdinaryMeasures

/-! # Matching kernels from the ordinary geometric comparison -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe y z

set_option maxHeartbeats 1800000 in
/-- The ordinary and identity comparisons on compatible kernels yield a
common Fourier kernel with Howe finiteness and the orbital integral bound. -/
def GeometricKernelStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ)
    {Y : Type y} [TopologicalSpace Y] {Z : Type z} [AddCommGroup Z] [TopologicalSpace Z]
    (a : Space G ≃ₜ Y) (b : Space H ≃ₜ+ Z)
    (A : OrdinaryRow K D → Distribution Y) (B : OrdinaryRow K D → Distribution Z)
    (T : Module.End ℂ (SchwartzBruhat Y)) (U : Module.End ℂ (SchwartzBruhat Z)),
    C.CarriesRoots → OrdinaryGeometry C D → C.Compatible P R Q →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} →
    (∀ i f, A i f = (ordinarySource K D).values P (pullback a f) i) →
    (∀ i g, B i g = (ordinaryTarget K D).values Q (pullback b.toHomeomorph g) i) →
    (∀ f, pullback a (T f) = P.hat (pullback a f)) →
    (∀ g, pullback b.toHomeomorph (U g) = Q.hat (pullback b.toHomeomorph g)) →
    KernelMatching.{0} A B T U (P.gamma / Q.gamma) ∧
    ∀ f g, (∀ i, A i f = B i g) ↔
      OrdinaryMatches K D P Q (pullback a f) (pullback b.toHomeomorph g)

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.GeometricKernelStatement
