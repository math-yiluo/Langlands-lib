import Langlands.Stabilization.Elliptic.RegularCoefficient
import Langlands.Stabilization.Elliptic.SL2.StrongIndex
import Langlands.Stabilization.Elliptic.SL2.LabesseLanglands
import Langlands.Endoscopy.EllipticSL2.Scheme

/-! # Endoscopic triples contributing to the regular elliptic terms of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme Endoscopy.Generic Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option genInjectivity false

variable {F : Type} [Field F] [NumberField F] {p : ∀ E : Quadratics F, Presentation E}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- Geometric class obtained by applying a group isomorphism to a section. -/
def classVia {J H : GroupScheme (Spec (CommRingCat.of F))}
    (u : J ≅ H) (x : SectionPoints F J) : GeometricClass F H :=
  ConjClasses.mk (extendSection F H (AlgebraicClosure F) (rationalPoints.map u.hom x))

/-- The identity triple and the transfer of the unit of the Kottwitz group. -/
structure NeutralTransfer (e : EllipticTrace F ≃ StrongClass F (group F))
    (M : DualModel F (group F) L) (A : EllipticTriple F L) where
  iso : group F ≅ A.H
  classes : EllipticTrace F ≃ EndoscopicClasses M A
  point : ∀ t, (classes t).val.geometric = classVia iso (e t).rep.element
  pair : ∀ t (q : RegularPair F (group F)),
    ComesFrom M A (classes t) q ↔ q.1 = e t ∧ q.2 = 1

/-- The quadratic torus and transfer of the nonidentity Kottwitz element. -/
structure TorusTransfer (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F))
    (M : DualModel F (group F) L) (A : EllipticTriple F L) (E : Quadratics F) where
  iso : (schemeTorus (p E).d).toGrp ≅ A.H
  classes : RegularPoints (p E).d ≃ EndoscopicClasses M A
  point : ∀ z, (classes z).val.geometric =
    classVia iso ((rationalTorusEquiv (p E).d).symm z.val)
  pair : ∀ z (q : RegularPair F (group F)),
    ComesFrom M A (classes z) q ↔
      q.1 = e (I.tr ⟨E, z⟩) ∧ q.2 ≠ 1

/-- Classes of triples meeting the regular locus and their transfer maps.
The index `none` denotes the identity, and `some E` the norm-one torus of `E`. -/
structure TransferIndex (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F))
    (M : DualModel F (group F) L) (R : TripleSection F L) where
  index : Option (Quadratics F) ↪ R.reps
  active : ∀ i : R.reps, Nonempty (EndoscopicClasses M i.val) ↔ i ∈ Set.range index
  neutral : NeutralTransfer e M (index none).val
  torus : ∀ E, TorusTransfer I e M (index (some E)).val E

/-- The general correspondence of regular pairs in trace coordinates,
including the two orders of the outer groups and the resulting coefficients. -/
def TransferStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p) (e : EllipticTrace F ≃ StrongClass F (group F)),
    (∀ t, (e t).geometric = I.cl t) →
    ∀ (L : MatrixLGroup Gal(AlgebraicClosure F/F)) (M : DualModel F (group F) L)
      (R : TripleSection F L),
      Nonempty (TransferIndex I e M R) ∧
      ∀ B : TransferIndex I e M R,
        (let i := B.index none
         Nat.card i.val.D.Out = 1 ∧ (R.coeff i).data.G.tau = 1 ∧
           (R.coeff i).data.H.tau = 1 ∧ Coefficient.kottwitzCoefficient (R.coeff i).data = 1) ∧
        ∀ (E : Quadratics F) (D : TorusDatum E),
          let i := B.index (some E)
          Nat.card i.val.D.Out = 2 ∧ (R.coeff i).data.G.tau = 1 ∧
            (R.coeff i).data.H.tau = 2 ∧
            Coefficient.kottwitzCoefficient (R.coeff i).data = D.iota ∧ D.iota = 1 / 4

end Langlands.Stabilization.Elliptic.SL2
