import Langlands.Endoscopy.Generic.GeometricFactors
import Langlands.Endoscopy.Tempered.KernelRowsStatement

/-! # Finite lattice tests from comparison with two target factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel LieTrace MeasureTheory Tempered
open Hecke.TestFunction Tempered.KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- On the ordinary rows enlarged by the two independent transversals,
produce regular measured rows, the matching equivalence and both finite tests. -/
def GeometricCosetsStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    (ctx : OrdinaryContext K G S H) (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (J : Kernel S ψ) (Q : Kernel H ψ) (A : Kernel L ψ) (B : Kernel R ψ)
    (e : Space H ≃L[F] (Space L × Space R))
    (_hroot : ctx.CarriesRoots) (_hgeom : OrdinaryGeometry ctx D) (hcompat : ctx.Compatible P J Q)
    (_hcomp : OrdinaryComparison K D P Q) (_hi : OrdinaryComparison K (identityLieData K H) Q Q)
    (_hhowe : OrbitalHoweStatement.{0}) (_hbound : OrbitalBoundStatement.{0})
    (ha : LieTrace.Converges A) (hb : LieTrace.Converges B),
    (∀ x y, prodBilinForm A.pairing.form B.pairing.form (e x) (e y) = Q.pairing.form x y) →
    (∀ r : OrdinaryRow K D, ClassProduct K Q A B e r.y) →
    let I := Σ r : OrdinaryRow K D, Orbits L (LieKernel.stable L K (e r.y).1) ×
      Orbits R (LieKernel.stable R K (e r.y).2)
    let U : OrbitalRows L I := ⟨fun i => i.2.1.n, fun i => i.2.1.point, fun _ _ => 1⟩
    let V : OrbitalRows R I := ⟨fun i => i.2.2.n, fun i => i.2.2.point, fun _ _ => 1⟩
    ∃ (hx : ∀ i j, Regular G ((ordinarySource K D).point i j))
      (hy : ∀ i j, Regular L (U.point i j)) (hz : ∀ i j, Regular R (V.point i j)),
    let X := fun i : I => rows P hcompat.1.converges (ordinarySource K D) hx i.1
    let Y := rows A ha U hy
    let Z := rows B hb V hz
    letI := IsModuleTopology.isTopologicalAddGroup F (Space G)
    letI := IsModuleTopology.isTopologicalAddGroup F (Space L)
    letI := IsModuleTopology.isTopologicalAddGroup F (Space R)
    letI := t2Space_of_finiteDimensional F (Space L)
    letI := t2Space_of_finiteDimensional F (Space R)
    letI := secondCountableTopology_of_finiteDimensional F (Space L)
    letI := secondCountableTopology_of_finiteDimensional F (Space R)
    let a := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
    let b := isSelfDualBicharacter_pairingCharacter ψ A.pairing.symmetric A.pairing.nonsingular
    let d := isSelfDualBicharacter_pairingCharacter ψ B.pairing.symmetric B.pairing.nonsingular
    (∀ f g, (∀ i, (X i).value f = Distribution.tensor (Y i).value (Z i).value g) ↔
      OrdinaryMatches K D P Q f (pullback e.toHomeomorph g)) ∧
    (∀ x : LatticeCoset (Space G), ∃ n : ℕ, ∃ u : Fin n → LatticeCoset (Space L),
      ∃ v : Fin n → LatticeCoset (Space R), ∀ S : Finset I, ∃ w : Fin n → ℂ, ∀ i ∈ S,
        (X i).volume x = ∑ j, w j * ((Y i).volume (u j) * (Z i).volume (v j))) ∧
    (∀ (i : I) (T : Finset (LatticeCoset (Space G)))
      (T' : Finset (LatticeCoset (Space L) × LatticeCoset (Space R))),
      ∃ S : Finset I, ∃ w : I → ℂ,
        (∀ x ∈ T, (P.gamma / Q.gamma) * (X i).gauss P.dx a x = ∑ j ∈ S, w j * (X j).volume x) ∧
        (∀ x ∈ T', (Y i).gauss A.dx b x.1 * (Z i).gauss B.dx d x.2 =
          ∑ j ∈ S, w j * ((Y j).volume x.1 * (Z j).volume x.2)))

#check GeometricCosetsStatement
end Langlands.Endoscopy.Generic
