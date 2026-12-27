import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.Endoscopy.LocalDuality.ComponentsProof

/-! # Character indices in the Tamagawa ratio -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.AlgebraicFundamentalGroup

variable {F : Type} [Field F] [NumberField F]
    {G H D E : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The component group of the Galois fixed dual centre, written additively. -/
abbrev fixedCentreComponents (a : Choice F G) :=
  Additive (Endoscopy.LocalDuality.Components (Elliptic.centreAction a))

/-- Order of the cokernel on rational characters in Kottwitz (5.2.3). -/
def restrictionIndex (i : Z.toGrp ⟶ H) : ℕ :=
  Nat.card (rationalCharacters Z.toGrp ⧸ (characterRestrict i).range)

/-- The exact sequence on components and the cohomological comparison
used in Kottwitz §5.3 for a central quotient with induced kernel. -/
structure TamagawaSequence (i : Z.toGrp ⟶ H) (a : Choice F G) (b : Choice F H) where
  projection : H ⟶ G
  central : CentralQuotient i projection
  boundary : rationalCharacters Z.toGrp →+ fixedCentreComponents a
  map : fixedCentreComponents a →+ fixedCentreComponents b
  ker_boundary : boundary.ker = (characterRestrict i).range
  ker_map : map.ker = boundary.range
  onto : Function.Surjective map
  localization : Coefficient.kerOne (Elliptic.centreAction a) (Elliptic.centreAction_open a) ≃
    Coefficient.kerOne (Elliptic.centreAction b) (Elliptic.centreAction_open b)

namespace TamagawaSequence

variable {i : Z.toGrp ⟶ H} {a : Choice F G} {b : Choice F H}
    (T : TamagawaSequence i a b)

theorem index : restrictionIndex i = Nat.card T.boundary.range := by
  rw [restrictionIndex, ← T.ker_boundary]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange T.boundary).toEquiv

include T in
theorem index_pos : 0 < restrictionIndex i := by
  have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  have : Finite (fixedCentreComponents a) :=
    (Endoscopy.LocalDuality.componentDuality (Elliptic.centreAction a)).2.1
  rw [T.index]
  exact Nat.card_pos

include T in
theorem components : Nat.card (fixedCentreComponents a) =
    Nat.card (fixedCentreComponents b) * restrictionIndex i := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup T.map.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective T.map T.onto).toEquiv,
    T.ker_map, T.index]

include T in
theorem factor : tamagawaFactor a = tamagawaFactor b * restrictionIndex i := by
  unfold tamagawaFactor Coefficient.tauOne
  change (Nat.card (fixedCentreComponents a) : ℚ) / _ =
    (Nat.card (fixedCentreComponents b) : ℚ) / _ * _
  rw [T.components, Nat.card_congr T.localization, Nat.cast_mul, div_mul_eq_mul_div]

omit [NumberField F] in
/-- Restriction to the upper descendant gives the same image on the kernel
when every rational character there extends to the ambient group. -/
theorem index_eq {j : Z.toGrp ⟶ E} (m : E ⟶ H) (h : j ≫ m = i)
    (he : Function.Surjective (characterRestrict m)) : restrictionIndex i = restrictionIndex j := by
  have hr : (characterRestrict i).range = (characterRestrict j).range := by
    rw [← h, characterRestrict_comp]
    ext χ
    constructor
    · rintro ⟨ψ, rfl⟩
      exact ⟨characterRestrict m ψ, rfl⟩
    · rintro ⟨ψ, rfl⟩
      obtain ⟨φ, rfl⟩ := he ψ
      exact ⟨φ, rfl⟩
  rw [restrictionIndex, restrictionIndex, hr]

include T in
/-- Cancellation in the ratio appearing in the stable coefficient. -/
theorem ratio {j : Z.toGrp ⟶ E} {d : Choice F D} {e : Choice F E}
    (U : TamagawaSequence j d e) (m : E ⟶ H) (h : j ≫ m = i)
    (he : Function.Surjective (characterRestrict m)) :
    (tamagawaFactor a : ℂ) * (tamagawaFactor d : ℂ)⁻¹ =
      (tamagawaFactor b : ℂ) * (tamagawaFactor e : ℂ)⁻¹ := by
  have hn : (restrictionIndex i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.index_pos.ne'
  rw [T.factor, U.factor, ← index_eq m h he]
  push_cast
  rw [mul_inv_rev, mul_assoc, ← mul_assoc (restrictionIndex i : ℂ), mul_inv_cancel₀ hn, one_mul]

end TamagawaSequence
end Langlands.Stabilization.Geometric.Descent
