import Langlands.Stabilization.Singular.RelativeCentre

/-! # The exact sequence and relative Tamagawa ratio for singular terms -/

noncomputable section

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Endoscopy.LocalDuality Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The dual-centre factor of a connected reductive group. -/
abbrev relativeTamagawa {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) : ℚ :=
  tauOne (centreAction hG) (Elliptic.centreAction_open (chosenChoice F G hG))

/-- The exact sequence on p. 395 for a surjection on fundamental groups with
elliptic relative character module, and its cardinality consequence. -/
def RelativeRatioStatement {F : Type} [Field F] [NumberField F]
    {I G : GroupScheme (Spec (CommRingCat.of F))}
    (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G) : Prop :=
  Function.Surjective (fundamentalGroupMap F (AlgebraicClosure F) I G hI hG i) →
  IsElliptic hI hG i → Finite (DualCentreSha hG) → Finite (DualCentreSha hI) →
  Finite (fixedDual (relativeAction hI hG i)) ∧
  Function.Bijective (component (relativeAction hI hG i)) ∧
  Finite (kottwitzGroup hI hG i) ∧
  Finite (Components (centreAction hG)) ∧ Finite (Components (centreAction hI)) ∧
  (∃ (j : Components (centreAction hG) →* Components (centreAction hI))
    (q : Components (centreAction hI) →* kottwitzGroup hI hG i)
    (δ : kottwitzGroup hI hG i →* Multiplicative (DualCentreSha hG)),
    (∀ z, j (component (centreAction hG) z) = component (centreAction hI) (fixedInclusion hI hG i z)) ∧
    (∀ t, q (component (centreAction hI) t) = fixedProjection hI hG i t) ∧
    (∀ κ c, (δ κ).toAdd = c ↔ HasBoundary hI hG i κ c) ∧
    Function.Injective j ∧ j.range = q.ker ∧ q.range = δ.ker ∧
    ∀ c, dualCentreShaMap hI hG i c = 0 ↔ ∃ κ, (δ κ).toAdd = c) ∧
  (Nat.card (DualCentreSha hI ⧸ (dualCentreShaMap hI hG i).range) : ℚ) /
    Nat.card (kottwitzGroup hI hG i) = relativeTamagawa hG / relativeTamagawa hI

end Langlands.Stabilization.Singular
