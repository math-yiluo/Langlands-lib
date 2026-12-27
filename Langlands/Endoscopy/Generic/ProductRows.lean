import Langlands.Endoscopy.Generic.FactorKernel
import Langlands.Endoscopy.Tempered.FactorDilationStatement
import Langlands.Endoscopy.Tempered.CompactMeasuresStatement

/-! # The ordinary comparison on the three actual families of orbit rows -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace MeasureTheory Tempered
open Hecke.TestFunction Tempered.KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe o t

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A scheme product and compact normalization supply the independent
stable transversals and the actual orbit rows for the Fourier comparison. -/
def ProductRowsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (p : H ⟶ L) (q : H ⟶ R),
    (∀ X : Over (Spec (CommRingCat.of F)), Function.Bijective
      (fun x : X ⟶ H.X => (x ≫ p.hom.hom, x ≫ q.hom.hom))) →
    IsConnectedReductive G → IsConnectedReductive H →
    IsConnectedReductive L → IsConnectedReductive R →
    ∃ e : Space H ≃L[F] (Space L × Space R),
      (∀ x, e x = (Lie.targetMapLinear p F x, Lie.targetMapLinear q F x)) ∧
      ∀ (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
        (P : Kernel G ψ) (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
        {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω]
        (m : Measure Ω) (r : Ω → OrdinaryRow K D) {W : Type t} [TopologicalSpace W]
        (c : Space H → W),
        let β := prodBilinForm A.pairing.form B.pairing.form
        OrdinaryIntegrals D P Q m r c →
        Q.dg.val.map (fun g => (rationalPoints.map p g, rationalPoints.map q g)) =
          A.dg.val.prod B.dg.val →
        CompactNormalized Q.measures → CompactNormalized A.measures → CompactNormalized B.measures →
        (∀ x y, β (e x) (e y) = Q.pairing.form x y) →
        Function.Surjective (fun i : FactorIndex K D e => i.1) ∧
        (∀ s : OrdinaryRow K D, ClassProduct K Q A B e s.y) ∧
        ∃ (hp : LieTrace.Converges P) (ha : LieTrace.Converges A) (hb : LieTrace.Converges B)
          (hX : ∀ i j, Regular G ((ordinarySource K D).point i j))
          (hY : ∀ i j, Regular L ((factorLeft K D e).point i j))
          (hZ : ∀ i j, Regular R ((factorRight K D e).point i j)),
          let X := fun i : FactorIndex K D e => (rows P hp (ordinarySource K D) hX i.1).value
          let Y := fun i => (rows A ha (factorLeft K D e) hY i).value
          let Z := fun i => (rows B hb (factorRight K D e) hZ i).value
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
              KernelMatching.{o} X C P.hat
                (bicharacterFourierSB d (isSelfDualBicharacter_pairingCharacter ψ hs hn)) delta

end Langlands.Endoscopy.Generic
