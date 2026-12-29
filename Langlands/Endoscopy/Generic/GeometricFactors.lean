import Langlands.Endoscopy.Generic.GeometricKernel
import Langlands.Endoscopy.Generic.StableProduct
import Langlands.Endoscopy.Generic.FourierCoordinates
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi

/-! # Geometric comparison with two target factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace MeasureTheory Tempered
open Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe i

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Use product Lie coordinates and independent stable representatives to
obtain the common kernel with the positive-sign Fourier transfer constant. -/
def GeometricFactorsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (ctx : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (J : Kernel S ψ) (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (e : Space H ≃L[F] (Space L × Space R)) {I : Type i} (q : I → OrdinaryRow K D)
    (U : ∀ j, Orbits L (LieKernel.stable L K (e (q j).y).1))
    (V : ∀ j, Orbits R (LieKernel.stable R K (e (q j).y).2))
    (X : I → Distribution (Space G)) (Y : I → Distribution (Space L)) (Z : I → Distribution (Space R)),
    let β := prodBilinForm A.pairing.form B.pairing.form
    ctx.CarriesRoots → OrdinaryGeometry ctx D → ctx.Compatible P J Q →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} →
    (∀ x y, β (e x) (e y) = Q.pairing.form x y) →
    (∀ r : OrdinaryRow K D, ClassProduct K Q A B e r.y) → Function.Surjective q →
    (∀ i f, X i f = (ordinarySource K D).values P f (q i)) →
    (∀ i f, Y i f = ∑ j, A.J ((U i).point j) f) →
    (∀ i f, Z i f = ∑ j, B.J ((V i).point j) f) →
    letI := t2Space_of_finiteDimensional F (Space L)
    letI := t2Space_of_finiteDimensional F (Space R)
    letI := secondCountableTopology_of_finiteDimensional F (Space L)
    letI := secondCountableTopology_of_finiteDimensional F (Space R)
    let C := fun i => Distribution.tensor (Y i) (Z i)
    let delta := fourierTransferFactor ψ P.pairing.form β
    Q.dx.map e = A.dx.prod B.dx ∧ P.gamma / Q.gamma = delta ∧
    (∀ f g, (∀ i, X i f = C i g) ↔ OrdinaryMatches K D P Q f (pullback e.toHomeomorph g)) ∧
    ∃ (hs : β.IsSymm) (hn : β.Nondegenerate),
      letI := IsModuleTopology.isTopologicalAddGroup F (Space L × Space R)
      letI := locallyCompactSpace_of_finiteDimensional F (Space L × Space R)
      letI := secondCountableTopology_of_finiteDimensional F (Space L × Space R)
      letI := compactOpenExhaustion_of_finiteDimensional F (Space L × Space R)
      ∀ (d : Measure (Space L × Space R)) [d.IsAddHaarMeasure], d = A.dx.prod B.dx →
        KernelMatching.{0} X C P.hat
          (bicharacterFourierSB d (isSelfDualBicharacter_pairingCharacter ψ hs hn)) delta

#check GeometricFactorsStatement
end Langlands.Endoscopy.Generic
