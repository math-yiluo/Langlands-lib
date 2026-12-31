import Langlands.Stabilization.TwistedElliptic.MWPrenormRealizationProof

/-! # The ordinary stable-class map in a prescribed Borel pair -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

/-- The unique stable-class map characterized by ordinary prenorms. -/
def chiOrd (hG : IsConnectedReductive G) (A : MW.Frame L) (D : TwistedInnerForm θ L) :
    MW.StableClasses hG θ → MW.Stab A D :=
  ((mwPrenormRealization.{0}.2.2.choose_spec L).2 hG D A).choose

variable {A : MW.Frame L} {D : TwistedInnerForm θ L}

/-- Compute the positive representative at a specified transporter into the frame.
The correction of the translated cochain lies in the neutral centralizer. -/
def Readout (r : MW.Semisimple θ) (x : Geom L.group) (p : MW.Parameter A D) : Prop :=
  let q := D.translate x (geometricPoint r.val)
  A.T.Represents q p.val.mu ∧ ∀ σ : Gal F,
    ∃ n, A.T.Carries A.T n (p.val.ω σ) ∧ A.Based n σ q (D.z σ * q) ∧
      n * (D.translatedCochain x σ)⁻¹ ∈ L.connectedPoints q

/-- On the connected centralizer use the induced Borel. On the torus use
`ω(σ)σ`, before multiplication by the inverse central translation. -/
def BasedAction (p : MW.Parameter A D) (q : Geom L.group) : Prop :=
  ∀ σ : Gal F,
    p.val.action σ p.val.mu = A.T.centralTwist D σ * p.val.mu ∧
    ∀ n, A.T.Carries A.T n (p.val.ω σ) → A.Based n σ q (D.z σ * q) →
      (∀ g : Geom L.group, n * (σ • g) * n⁻¹ ∈ L.connectedPoints q ↔ g ∈ L.connectedPoints q) ∧
      ∀ t : A.T.Points, A.T.Represents (n * (σ • A.T.incl t) * n⁻¹)
        (p.val.action σ (A.T.conorm t))

/-- MW VII.1.1–3 in a fixed quasi-split frame, allowing an arbitrary rational
semisimple point, a prescribed torus transporter and every ordinary prenorm. -/
def OrdinaryParametersStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {θ : G ≅ G} (A : MW.Frame L) (D : TwistedInnerForm θ L),
    Function.Injective (chiOrd hG A D) ∧
    (∀ (r : MW.Semisimple θ) (X : LPair D), X.IsPrenorm r.val →
      ∀ p : MW.Parameter A D, MW.Associated X p →
        chiOrd hG A D (MW.cls hG r) = Quotient.mk (MW.conjugacy A D) p) ∧
    (∀ (r : MW.Semisimple θ) (x : Geom L.group),
      D.translate x (geometricPoint r.val) ∈ A.T.incl.range →
        ∃! p : MW.Parameter A D, Readout r x p) ∧
    (∀ (r : MW.Semisimple θ) (x : Geom L.group) (p : MW.Parameter A D), Readout r x p →
      chiOrd hG A D (MW.cls hG r) = Quotient.mk (MW.conjugacy A D) p ∧
      BasedAction p (D.translate x (geometricPoint r.val)) ∧
      ∀ (s : MW.Semisimple θ) (y : Geom L.group) (u : MW.Parameter A D), Readout s y u →
        (StablyConjugate hG θ r.val s.val ↔ p.val.BasedConjugate u.val)) ∧
    (IsQuasiSplit G → MW.InnerTwist θ →
      (∀ p : MW.Parameter A D, ∃ r : MW.Semisimple θ, MW.Realizes p r) ∧
        Function.Bijective (chiOrd hG A D))

end Langlands.Stabilization.Descent.PrenormParameters
