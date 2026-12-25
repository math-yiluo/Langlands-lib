import Langlands.Stabilization.Geometric.SL2IdentityOrbit
import Langlands.Stabilization.Geometric.SL2GeometricFactorProof

/-! # Evaluation of the split identity orbit -/

universe u

namespace Langlands.Stabilization.Geometric

namespace SplitIdentity

private theorem orbit_one (W : Type u) [Group W] [Finite W] :
    Nat.card (singleton W).Orbit = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨(singleton W).point, MulAction.mem_orbit_self _⟩, fun _ => Subtype.ext
    (Subsingleton.elim (α := PUnit.{u+1}) _ _)⟩

private theorem ker_one {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card e.toMonoidHom.ker = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨1, fun x => Subtype.ext (e.injective ?_)⟩
  change e x.val = e 1
  rw [map_one]
  exact x.property

private theorem sum_one {I : Type*} (h : Nat.card I = 1) (z : ℂ) :
    (∑ᶠ _ : I, z) = z := by
  obtain ⟨i, hi⟩ := Nat.card_eq_one_iff_exists.mp h
  exact finsum_eq_single _ i fun j hj => (hj (hi j)).elim

end SplitIdentity

open SplitIdentity

/-- On both sides of the rearrangement the identity orbit of the split
diagonal torus has one label, of weight one half; removing the identity
contribution leaves zero. -/
theorem sl2IdentityOrbit : SL2IdentityOrbitStatement.{u} := by
  intro F _ _
  have hw : Nat.card (sl2DiagonalWeyl F) = 2 := (sl2GeometricFactor F ∅).2.2.1
  have hfin := Nat.finite_of_card_ne_zero (α := sl2DiagonalWeyl F) (by rw [hw]; decide)
  refine ⟨hw, hfin, ?_⟩
  let W := sl2DiagonalWeyl F
  let X := pair W
  have hl : Nat.card X.Left = 1 := by
    rw [LeviPairOrbit.Left, Nat.card_prod]
    change Nat.card (singleton PUnit.{u+1}).Orbit * Nat.card (singleton W).Orbit = 1
    rw [orbit_one, orbit_one, one_mul]
  have hr : Nat.card X.Right = 1 := by
    rw [LeviPairOrbit.Right, Nat.card_prod, Nat.card_prod]
    change Nat.card (singleton W).Orbit * (Nat.card (singleton W).Orbit *
      Nat.card (singleton W).Orbit) = 1
    rw [orbit_one, one_mul, one_mul]
  have hk : Nat.card X.ambient.project.ker = 1 := ker_one (stabilizer W)
  have hw' : Nat.card X.ambient.levis.group = 2 := hw
  have hwgt : X.ambient.ratio = 1 / 2 := by
    rw [LeviWeylAction.ratio, hk, hw', Nat.cast_one, Nat.cast_ofNat]
  have hg : X.groupCoefficient = 1 := by
    have ho : Nat.card X.outer.group = 1 := Nat.card_eq_one_iff_exists.mpr
      ⟨PUnit.unit, fun _ => Subsingleton.elim (α := PUnit.{u+1}) _ _⟩
    rw [LeviPairOrbit.groupCoefficient, ho]
    change ((1 : ℚ) : ℂ) / (↑(1 : ℕ) : ℂ) / ↑(1 : ℕ) = 1
    simp
  have hm : X.leviCoefficient = 1 := by
    have ho : Nat.card X.restrict.ker = 1 := ker_one (stabilizer W).symm
    rw [LeviPairOrbit.leviCoefficient, ho]
    change ((1 : ℚ) : ℂ) / (↑(1 : ℕ) : ℂ) / ↑(1 : ℕ) = 1
    simp
  have he : X.extensionCoefficient = 1 := by
    change (↑(1 : ℕ) : ℂ) / ↑(1 : ℕ) = 1
    simp
  have ha : X.leftWeight = 1 / 2 := by
    rw [LeviPairOrbit.leftWeight, hg, one_mul]
    exact hwgt
  have hb : X.rightWeight = 1 / 2 := by
    rw [LeviPairOrbit.rightWeight, hm, he, mul_one, mul_one, hwgt]
  refine ⟨hl, hr, hk, hwgt, hg, hm, he, ha, hb, ?_⟩
  intro z
  change (∑ᶠ _ : X.Left, X.leftWeight * z) = _ ∧
    (∑ᶠ _ : X.Right, X.rightWeight * z) - X.ambient.ratio * z = 0
  rw [sum_one hl, sum_one hr, ha, hb, hwgt, sub_self]
  exact ⟨rfl, rfl⟩

end Langlands.Stabilization.Geometric
