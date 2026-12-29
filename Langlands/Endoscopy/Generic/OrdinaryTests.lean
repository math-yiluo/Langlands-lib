import Langlands.Endoscopy.Generic.GeometricKernel
import Langlands.Endoscopy.Generic.FourierCoordinates
import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement

/-! # Measured ordinary rows for a general endoscopic target -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace MeasureTheory Tempered
open Tempered.KernelRows Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe g h

set_option maxHeartbeats 2300000 in
/-- Ordinary geometric comparison gives finite tests on the two Lie algebras.
Homogeneity makes simultaneous dilations other rows of the same comparison. -/
def OrdinaryTestsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (R : Kernel S ψ) (Q : Kernel H ψ),
    C.CarriesRoots → OrdinaryGeometry C D → C.Compatible P R Q →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} →
    ∀ {U : Type g} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [MeasurableSpace U] [BorelSpace U] {du : Measure U}
      {V : Type h} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
      [MeasurableSpace V] [BorelSpace V] {dv : Measure V}
      {Z : Type} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
      [TopologicalSpace Z] [IsModuleTopology F Z] [MeasurableSpace Z] [BorelSpace Z] [MulAction U Z]
      {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
      [TopologicalSpace W] [IsModuleTopology F W] [MeasurableSpace W] [BorelSpace W] [MulAction V W]
      (a : Space G ≃L[F] Z) (b : Space H ≃L[F] W)
      {β : LinearMap.BilinForm F Z} (hs : β.IsSymm) (hn : β.Nondegenerate)
      {β' : LinearMap.BilinForm F W} (hs' : β'.IsSymm) (hn' : β'.Nondegenerate)
      (dz : Measure Z) [dz.IsAddHaarMeasure] (dw : Measure W) [dw.IsAddHaarMeasure]
      (X : OrdinaryRow K D → OrbitRow du Z) (Y : OrdinaryRow K D → OrbitRow dv W),
    (∀ x z, β (a x) (a z) = P.pairing.form x z) →
    (∀ y w, β' (b y) (b w) = Q.pairing.form y w) →
    P.dx.map a = dz → Q.dx.map b = dw →
    (∀ i f, (X i).value f = (ordinarySource K D).values P (pullback a.toHomeomorph f) i) →
    (∀ i g, (Y i).value g = (ordinaryTarget K D).values Q (pullback b.toHomeomorph g) i) →
    letI := IsModuleTopology.isTopologicalAddGroup F Z
    letI := IsModuleTopology.isTopologicalAddGroup F W
    P.gamma / Q.gamma = fourierTransferFactor ψ β β' ∧
    (∀ f g, LieMatches X Y f g ↔
      OrdinaryMatches K D P Q (pullback a.toHomeomorph f) (pullback b.toHomeomorph g)) ∧
    CosetVolumes X Y ∧
    CosetIntegrals X Y dz (isSelfDualBicharacter_pairingCharacter ψ hs hn)
      dw (isSelfDualBicharacter_pairingCharacter ψ hs' hn') (fourierTransferFactor ψ β β') ∧
    ∀ d d' : ℕ, (∀ x, Regular G x → orbitDim G x = d) →
    (∀ y, Regular H y → orbitDim H y = d') → KernelRows.Homogeneous D →
    ∀ (r : OrdinaryRow K D) (s : Fˣ) (n : ℕ), ∃ r' : OrdinaryRow K D,
      r'.y = (s ^ n) ^ 2 • r.y ∧
      (X r).ray d s n = (X r').value ∧ (Y r).ray d' s n = (Y r').value

end Langlands.Endoscopy.Generic
