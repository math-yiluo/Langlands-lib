import Langlands.Endoscopy.Generic.ProductTests
import Langlands.Endoscopy.Generic.KernelCosets

/-! # Ordered packet rows under the geometric comparison -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace MeasureTheory Tempered
open Hecke.TestFunction Tempered.KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe g h

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 6500 in
/-- Use ordinary geometry to supply the ordered coset tests after changing
both presentations of the rows while preserving their distributions. -/
def OrderedTestsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (p : H ⟶ L) (q : H ⟶ R),
    (∀ X : Over (Spec (CommRingCat.of F)), Function.Bijective
      (fun x : X ⟶ H.X => (x ≫ p.hom.hom, x ≫ q.hom.hom))) →
    ∀ e : Space H ≃L[F] (Space L × Space R),
    (∀ x, e x = (Lie.targetMapLinear p F x, Lie.targetMapLinear q F x)) →
    ∀ (ctx : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
      (P : Kernel G ψ) (N : Kernel S ψ) (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ),
    let β := prodBilinForm A.pairing.form B.pairing.form
    ctx.CarriesRoots → OrdinaryGeometry ctx D → ctx.Compatible P N Q →
    OrdinaryComparison K D P Q → OrdinaryComparison K (identityLieData K H) Q Q →
    OrbitalHoweStatement.{0} → OrbitalBoundStatement.{0} →
    IsConnectedReductive L → IsConnectedReductive R →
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

end Langlands.Endoscopy.Generic
