import Langlands.Stabilization.Descent.DescentPinnedSystem
import Langlands.Stabilization.Descent.DescentAmbientAction
import Langlands.Stabilization.Descent.DescentBasedCovers
import Langlands.Stabilization.Descent.ParticularAdjoint

/-! # A common pinning for the neutral twisted centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic GeometricRoot Endoscopy.Weighted Nonstandard StableParameters
open DescentGeometry ParticularAdjoint

/-- The signed centralizer systems are realized on their coroot lattice.
All raw parameters before the same chamber adjustment act there through
the chosen cover up to a Weyl correction. -/
def DescentActiveCoverStatement : Prop :=
  DescentPinnedSystemStatement → DescentBasedCoversStatement → DescentAmbientActionStatement →
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {J : GroupScheme (Spec (CommRingCat.of F))} {θ : J ≅ J}
    {A : MW.Frame L} {I : TwistedInnerForm θ L}
    (M : PrenormParameters.Model A I) (p : Pair M.coords) (Q : A.T.Geom),
    let R := EndoscopicTorus.OrbitRoot.prePair '' {a : A.T.OrbitRoot | a.active p.mu}
    Reduced R ∧ (∀ U : AmbientAction M p Q, Fold.Invariant R (Lattice p.mu) U.fixed) ∧
    ∃ (H G : Pinned F) (P : Fold.Placement H A.T.Usc) (X : DiagramDerivedCover G H),
      IsQuasiSplit H.group ∧ H.RationalChamber ∧ IsQuasiSplit G.group ∧ G.RationalChamber ∧
      CoverIsogeny.Based X ∧ Nonempty (Fold.Coordinates R (Lattice p.mu) P) ∧
      ∀ (q : Pair M.coords) (U : AmbientAction M q Q), q.mu = p.mu →
        (∀ σ, q.omega σ * (p.omega σ)⁻¹ ∈ M.central p.mu) → Fold.WeylOnCover U.fixed P X

end Langlands.Stabilization.Descent
