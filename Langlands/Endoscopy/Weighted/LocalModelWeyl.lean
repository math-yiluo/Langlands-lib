import Langlands.Endoscopy.Weighted.KostantLevi

/-! # Weyl orders of groups in Levi coordinates -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted.LeviCoordinates

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] {D : BasedDatum} {S : Set D.I} {q : SplitPinning G}
    (L : LeviCoordinates q D S)

include L

/-- The actual Weyl order divides the order attached to the ambient datum. -/
theorem weyl_dvd : Nat.card q.rootDatum.weylGroup ∣ Nat.card D.datum.weylGroup := by
  let f := (RootPairing.Equiv.weightHom q.rootDatum).domRestrict q.rootDatum.weylGroup
  have hf : Function.Injective f.rangeRestrict := fun _ _ h =>
    Subtype.ext (RootPairing.Equiv.weightHom_injective _ (congrArg Subtype.val h))
  refine dvd_trans (Subgroup.card_dvd_of_injective f.rangeRestrict hf) ?_
  change Nat.card ((RootPairing.Equiv.weightHom q.rootDatum).domRestrict
    q.rootDatum.weylGroup).range ∣ _
  rw [← L.weyl_image]
  refine dvd_trans (Subgroup.card_map_dvd _ _) (dvd_trans (Subgroup.card_dvd_of_le
    (leviWeyl_le S)) ?_)
  rw [leviWeyl_univ]
  exact Subgroup.card_range_dvd _

/-- In prime characteristic the one ambient exclusion suffices for each pinning. -/
theorem weyl_isUnit {p : ℕ} [CharP K p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup) :
    IsUnit (Nat.card q.rootDatum.weylGroup : K) := by
  exact isUnit_iff_ne_zero.mpr fun h => hw (dvd_trans ((CharP.cast_eq_zero_iff K p _).mp h)
    L.weyl_dvd)

end Langlands.Endoscopy.Weighted.LeviCoordinates
