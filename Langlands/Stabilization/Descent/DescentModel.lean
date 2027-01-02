import Langlands.Stabilization.Descent.DescentChamber
import Langlands.Stabilization.TwistedElliptic.MWLocal

/-! # A split pinning on the actual connected centralizer for geometric descent -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent
open GroupScheme TwistedElliptic

namespace DescentModel

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

/-- The neutral component of the full geometric centralizer. -/
abbrev neutral (L : QuasiSplitChart F) (q : Geom L.group) :=
  identityComponent (MW.Neutral.C L q).group

/-- The scheme-theoretic torus and Borel intersections and a regular direction
selecting the positive chamber of the pinning. -/
def Intersections (A : MW.Frame L) (q : Geom L.group)
    [IsAffineHom (neutral L q).X.hom] (P : SplitPinning (neutral L q)) : Prop :=
  SubgroupFunctor.range P.inclusion = (SubgroupFunctor.range A.P.t).comap (MW.Local.incl L q) ∧
  ∃ ν : cocharacterLattice P.torus, IsRegularCocharacter P.inclusion ν ∧
    (∀ a, P.base.IsPos a ↔ 0 < latticePairing P.torus (P.rootDatum.root a) ν) ∧
    Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ P.inclusion) =
      (SubgroupFunctor.range A.P.b).comap (MW.Local.incl L q)

end DescentModel

open DescentModel

/-- The actual neutral group admits a pinned algebraic model with the torus
and positive chamber used in the modified action. -/
def DescentModelStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
    (A : MW.Frame L) (q : Geom L.group), q ∈ A.T.incl.range →
    ∃ (_ : IsAffineHom (neutral L q).X.hom) (P : SplitPinning (neutral L q))
      (e : rationalPoints (neutral L q) ≃* L.connectedPoints q),
      (∀ y, geomEquiv L.group (rationalPoints.map (MW.Local.incl L q) y) = (e y).val) ∧
      Intersections A q P ∧ DescentSemilinear.Algebraic e ∧ DescentPinned.Torus A P e ∧
      DescentChamber.Compatible A P e

end Langlands.Stabilization.Descent
