import Langlands.Stabilization.Singular.TorusTransporter
import Langlands.Stabilization.Singular.ObstructionProjection
import Langlands.Endoscopy.LocalDuality.FundamentalClasses

/-! # The two lattices for the obstruction at a strongly regular element -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Singular

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Elliptic Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace TorusTransporter

variable {F : Type} [Field F] [NumberField F] {J : GroupScheme (Spec (CommRingCat.of F))}
  (a : Choice F J)

local notation "K" => AlgebraicClosure F

abbrev hT : IsConnectedReductive a.torus.toGrp :=
  IsTorus.isConnectedReductive_of_fieldSplitting a.isMaximal.1

abbrev hS : IsConnectedReductive a.scTorus.toGrp :=
  IsTorus.isConnectedReductive_of_fieldSplitting a.scPreimage_isTorus

/-- Canonical torus comparison on the first dual centre. -/
abbrev scFundamental : (scAction a).IntertwiningMap (centreAction (hS a)) :=
  torusToFundamental F K a.scTorus a.scPreimage_isTorus

/-- The relative character module for the inclusion of the maximal torus. -/
abbrev relative := relativeAction (hT a) a.isCover.isConnectedReductive a.inclusion

/-- The map to the relative lattice agrees with the map of cocharacters of
`T₁ → T`, after passing to the fundamental group of `T`. -/
def IsLatticeComparison (R : (scAction a).Equiv (relative a)) : Prop :=
  ∀ x, (R x).val = torusToFundamental F K a.torus a.isMaximal.1 (a.corootMap K x)

end TorusTransporter

open TorusTransporter

/-- The component map of §6.5 and its computation in maximal torus coordinates. -/
def TorusLatticeStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G) (hr : r.IsRegularElliptic) (hi : RepresentsPreimage r)
    (e : Components (relative r.a) ≃* Components (centreAction (hS r.a))),
    (datum r hr hi).IsComponentComparison (hI := hS r.a) e →
    (∃! R, IsLatticeComparison r.a R) ∧
    IsElliptic (hT r.a) r.a.isCover.isConnectedReductive r.a.inclusion ∧
    ∀ R, IsLatticeComparison r.a R → ∀ κ : fixedDual (relative r.a),
      ∃ z : fixedDual (centreAction (hS r.a)),
        e (component (relative r.a) κ) = component (centreAction (hS r.a)) z ∧
        fixedDualPullback (scFundamental r.a) z = fixedDualPullback R.toIntertwiningMap κ

end Langlands.Stabilization.Singular
