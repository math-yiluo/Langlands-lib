import Langlands.Endoscopy.Generic.ProductRows
import Langlands.Endoscopy.Generic.KernelCosets

/-! # Finite coset tests for the ordered orbital equations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace MeasureTheory Generic
open KernelRows Hecke.TestFunction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe o t g h

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 6500 in
/-- Both finite coset criteria, with the measures and inverse scalar used in
the regular coefficient test. The groups may be in packet coordinates. -/
def OrderedCosetsStatement : Prop :=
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
    ∀ (e : Space H ≃L[F] (Space L × Space R)),
    (∀ x, e x = (Lie.targetMapLinear p F x, Lie.targetMapLinear q F x)) →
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
    Q.dx.map e = A.dx.prod B.dx ∧ P.gamma / Q.gamma = fourierTransferFactor ψ P.pairing.form β ∧
    ∀ (hp : LieTrace.Converges P) (ha : LieTrace.Converges A) (hb : LieTrace.Converges B)
      (hX : ∀ i j, Regular G ((ordinarySource K D).point i j))
      (hY : ∀ i j, Regular L ((factorLeft K D e).point i j))
      (hZ : ∀ i j, Regular R ((factorRight K D e).point i j)),
    let X := fun i : FactorIndex K D e => rows P hp (ordinarySource K D) hX i.1
    let Y := rows A ha (factorLeft K D e) hY
    let Z := rows B hb (factorRight K D e) hZ
    letI := t2Space_of_finiteDimensional F (Space L)
    letI := t2Space_of_finiteDimensional F (Space R)
    letI := secondCountableTopology_of_finiteDimensional F (Space L)
    letI := secondCountableTopology_of_finiteDimensional F (Space R)
    letI := IsModuleTopology.isTopologicalAddGroup F (Space G)
    letI := IsModuleTopology.isTopologicalAddGroup F (Space L × Space R)
    ∀ {U : Type g} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [MeasurableSpace U] [BorelSpace U] {dg : Measure U} [MulAction U (Space G)]
      {V : Type h} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
      [MeasurableSpace V] [BorelSpace V] {dt : Measure V} [MulAction V (Space L × Space R)]
      (J : FactorIndex K D e → OrbitRow dg (Space G)) (M : FactorIndex K D e →
        OrbitRow dt (Space L × Space R)),
    (∀ i, (J i).value = (X i).value) →
    (∀ i, (M i).value = Distribution.tensor (Y i).value (Z i).value) →
    (∀ f g, LieMatches J M f g ↔ OrdinaryMatches K D P Q f (pullback e.toHomeomorph g)) ∧
    CosetVolumes J M ∧
    ∀ (hs : β.IsSymm) (hn : β.Nondegenerate) (d : Measure (Space L × Space R))
      [d.IsAddHaarMeasure] (δ : ℂ), d = A.dx.prod B.dx → P.gamma / Q.gamma * δ = 1 →
    CosetIntegrals J M P.dx
      (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)
      d (isSelfDualBicharacter_pairingCharacter ψ hs hn) δ⁻¹

end Langlands.Endoscopy.Tempered
