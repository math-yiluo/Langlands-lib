import Langlands.Stabilization.Singular.TorusLattice

/-! # Lifting conditions and the obstruction group for a torus -/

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

/-- Fixed points satisfying the lifting tests in relative coordinates. -/
abbrev liftable := Singular.kottwitzGroup (hT a) a.isCover.isConnectedReductive a.inclusion

/-- Their image on components, the group used for the projected obstruction. -/
abbrev componentImage := (liftable a).map (component (relative a))

/-- The image of a liftable point in the obstruction group. -/
def toImage : liftable a →* componentImage a :=
  ((component (relative a)).comp (liftable a).subtype).codRestrict _
    (fun x => ⟨x.val, x.property, rfl⟩)

/-- The torus identification carries each component to the corresponding
fixed point of the preimage dual torus. -/
def IsGroupComparison (R : (scAction a).Equiv (relative a))
    (W : componentImage a ≃* Elliptic.kottwitzGroup a) : Prop :=
  ∀ x : liftable a, (W (toImage a x)).val = fixedDualPullback R.toIntertwiningMap x.val

end TorusTransporter

open TorusTransporter

/-- Compatibility with all lifting tests, and identification of the two
obstruction groups in the elliptic case. -/
def TorusLiftStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F J) (R : (scAction a).Equiv (relative a)), IsLatticeComparison a R →
    (∀ {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F)) (κ : fixedDual (relative a)),
      κ ∈ Singular.liftableAt (hT a) a.isCover.isConnectedReductive a.inclusion d ↔
        fixedDualPullback R.toIntertwiningMap κ ∈ Elliptic.liftableAt a d) ∧
    (∀ κ : fixedDual (relative a), κ ∈ liftable a ↔
      fixedDualPullback R.toIntertwiningMap κ ∈ Elliptic.kottwitzGroup a) ∧
    (IsEllipticTorus a → Function.Bijective (toImage a) ∧ ∃! W, IsGroupComparison a R W)

end Langlands.Stabilization.Singular
