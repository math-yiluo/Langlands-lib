import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransfer

/-! # Isomorphism and multiplicity in the correspondence of regular elliptic pairs -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.Generic

open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
variable (M : DualModel F G L) (A B : GaloisEllipticTriple F L)

/-- A rational isomorphism of triples carries the first section to the stable
class of the second. -/
def CarriesClass (z : EndoscopicClasses M A) (w : EndoscopicClasses M B) (e : A.H ≅ B.H) : Prop :=
  A.IsIso B e ∧ ConjClasses.mk (extendSection F B.H (AlgebraicClosure F)
    (rationalPoints.map e.hom z.val.rep.element)) = w.val.geometric

/-- The stable classes for one fixed triple and one regular pair. -/
abbrev PairFibre (p : RegularPair F G) := {z : EndoscopicClasses M A // ComesFrom M A z p}

/-- Transport by a representative of a specified outer automorphism. -/
def OuterTransport (z w : EndoscopicClasses M A) (u : A.D.Out) : Prop :=
  ∃ x : A.D.aut, QuotientGroup.mk x = u ∧
    ∃ e : A.H ≅ A.H, A.Realizes A e x.val ∧ CarriesClass M A A z w e

/-- Isomorphism, uniqueness modulo rational adjoint points and the explicit
outer automorphism count of Kottwitz (1986), Lemma 9.7, for regular pairs. -/
def EndoscopicPairCorrespondenceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L),
    IsQuasiSplit G → (∀ a : Choice F G, IsSimplyConnected a.derived) →
    ∀ (p : RegularPair F G) (A : GaloisEllipticTriple F L) (z : EndoscopicClasses M A),
    ComesFrom M A z p →
    (∀ (B : GaloisEllipticTriple F L) (w : EndoscopicClasses M B),
      (ComesFrom M B w p ↔ ∃ e, CarriesClass M A B z w e) ∧
      ∀ e e', CarriesClass M A B z w e → CarriesClass M A B z w e' → A.InnerRelated B e e') ∧
    Finite A.D.Out ∧ Finite (PairFibre M A p) ∧
    Nat.card (PairFibre M A p) = Nat.card A.D.Out ∧
    ∃ φ : A.D.Out ≃ PairFibre M A p, ∀ u w, φ u = w ↔ OuterTransport M A z w.val u

end Langlands.Stabilization.Elliptic.GaloisTransfer
