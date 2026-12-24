import Langlands.Stabilization.Elliptic.GaloisTriple
import Langlands.Stabilization.Elliptic.RegularInnerForm
import Langlands.Stabilization.Elliptic.GaloisCoefficient

/-! # The global coefficient at an elliptic endoscopic triple -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Coefficient
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The centre coordinates of the datum of the triple: centre models of the ambient
L-group and of the extension, both over the absolute Galois group itself. -/
abbrev TripleCoefficient {F : Type} [Field F] [NumberField F]
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (A : GaloisEllipticTriple F L) := A.D.Coordinates

/-- One representative for every isomorphism class of elliptic triples, with
coordinates for the coefficient dictionary. -/
structure TripleSection (F : Type) [Field F] [NumberField F]
    (L : MatrixLGroup Gal(AlgebraicClosure F/F)) where
  reps : Set (GaloisEllipticTriple F L)
  unique : ∀ A : GaloisEllipticTriple F L, ∃! B : reps, A.Equivalent B.val
  coeff : ∀ A : reps, TripleCoefficient A.val

/-- The centres from the dictionary have the relative Tamagawa factors
of the groups in the regular trace formula. -/
def RegularCoefficientStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (S : RegularSetting F G) {L : MatrixLGroup Gal(AlgebraicClosure F/F)},
    Nonempty (DualModel F S.J L) →
    Nonempty (TripleSection F L) ∧
    ∀ A : GaloisEllipticTriple F L, Nonempty (TripleCoefficient A) ∧
      ∀ (C : TripleCoefficient A) (b : Choice F A.H),
        C.G.tau = groupTau S.a ∧ C.H.tau = groupTau b ∧
        0 < groupTau S.a ∧ 0 < groupTau b ∧
        A.D.value C =
          groupTau S.a * (groupTau b)⁻¹ * (Nat.card A.D.Out : ℚ)⁻¹

end Langlands.Stabilization.Elliptic.GaloisTransfer
