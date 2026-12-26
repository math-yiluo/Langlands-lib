import Langlands.Endoscopy.LieKernel.Comparison
import Langlands.Endoscopy.Tempered.WeilTransferStatement
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.Representation.Hecke.TestFunction

/-! # Fourier transforms and Weil constants in isometric Lie coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel MeasureTheory Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u v

/-- Transport the Lie self-dual measure, half-diagonal Weil index and Fourier
operator to coordinates on an arbitrary finite dimensional vector space. -/
def FourierCoordinatesStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {ψ : UnitaryAdditiveCharacter F} (Q : Kernel H ψ)
    {Y : Type v} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : Space H ≃L[F] Y) (β : LinearMap.BilinForm F Y),
    (∀ x z, β (e x) (e z) = Q.pairing.form x z) →
    Q.dx.map e = pairingSelfDualMeasure ψ β ∧
    Q.gamma = Theta.weilIndex (Tempered.halfDiagonal ψ β) ∧
    ∃ (hs : β.IsSymm) (hn : β.Nondegenerate),
      letI := IsModuleTopology.isTopologicalAddGroup F Y
      letI := locallyCompactSpace_of_finiteDimensional F Y
      letI := secondCountableTopology_of_finiteDimensional F Y
      letI := compactOpenExhaustion_of_finiteDimensional F Y
      let h := isSelfDualBicharacter_pairingCharacter ψ hs hn
      ∀ (d : Measure Y) [d.IsAddHaarMeasure], d = pairingSelfDualMeasure ψ β →
        ∀ f, pullback e.toHomeomorph (bicharacterFourierSB d h f) = Q.hat (pullback e.toHomeomorph f)

end Langlands.Endoscopy.Generic
