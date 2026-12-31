import Langlands.Endoscopy.Weighted.CyclicOrbitIndex
import Langlands.Endoscopy.Weighted.GeometricIntegralTest

/-! # The full-level test and compact labels on a Frobenius cycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open CyclicTwists MulAction
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {G J : Type u} [Group G] [CommGroup J] {S : LangSubgroup G} {I : Type t}
    {Y : Type w} [AddCommGroup Y]

/-- Projection from the product of geometric factors at the full level. -/
def fullCoordinate (S : LangSubgroup G) (n : ℕ) (i : Fin (n+1)) :
    ((Fin (n+1) → G) ⧸ (S.cycle n).integral) → G ⧸ S.integral :=
  Quotient.map' (fun g => g i) fun g h he => by
    rw [QuotientGroup.leftRel_apply] at he ⊢
    exact he i

namespace IndexedOrbits
variable (O : S.IndexedOrbits J I Y) (n : ℕ)

/-- Require the original test on each geometric factor. -/
def cycleTest (H : O.orbits.GeometricTest) : (O.cycle n).orbits.GeometricTest where
  keep y := ∀ i, H.keep (S.fullCoordinate n i y)
  pull x := by
    induction x using QuotientGroup.induction_on with
    | _ g => exact forall_congr' fun i => H.pull (QuotientGroup.mk (g i))
  frob y := by
    induction y using QuotientGroup.induction_on with
    | _ g =>
      change (∀ i, H.keep (QuotientGroup.mk (rotate n S.frob g i))) ↔
        ∀ i, H.keep (QuotientGroup.mk (g i))
      have h0 : H.keep (QuotientGroup.mk (rotate n S.frob g 0)) ↔
          H.keep (QuotientGroup.mk (g (Fin.last n))) := H.frob (QuotientGroup.mk (g (Fin.last n)))
      constructor
      · intro h i
        cases i using Fin.lastCases with
        | last => exact h0.mp (h 0)
        | cast j => simpa only [rotate_succ] using h j.succ
      · intro h i
        cases i using Fin.cases with
        | zero => exact h0.mpr (h _)
        | succ j => rw [rotate_succ]; exact h _

/-- Stabilizer preimage for the original list, before any change of representatives. -/
def level (i : I) : Subgroup J :=
  (stabilizer G (O.orbits.rep i)).comap O.orbits.embed

theorem level_cycle (i : I) : (O.cycle n).level i = (O.level i).map (diagonal n) :=
  O.orbits.cycle_level n O.action.toMonoidHom O.compat i

theorem level_cycle_le {K : Subgroup J} (i : I) (h : O.level i ≤ K) :
    (O.cycle n).level i ≤ K.map (diagonal n) := by
  rw [level_cycle]
  exact Subgroup.map_mono h

/-- The compact quotient indexing labels along the whole cycle is the one
for the return map. -/
def cycleLabels (K : Subgroup J) (i : I) :
    (K ⧸ (O.level i).subgroupOf K) ≃
      (K.map (diagonal n) ⧸ ((O.cycle n).level i).subgroupOf (K.map (diagonal n))) := by
  rw [level_cycle]
  have hi : Function.Injective (diagonal n (P := J)) := fun _ _ h => congrFun h 0
  let e := K.equivMapOfInjective (diagonal n) hi
  refine Quotient.congr e.toEquiv ?_
  intro x y
  rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
  change x⁻¹ * y ∈ _ ↔ (e x)⁻¹ * e y ∈ _
  rw [← map_inv, ← map_mul]
  exact (Subgroup.mem_map_iff_mem hi (K := O.level i) (x := (x⁻¹ * y : K).val)).symm

theorem level_cycle_index (K : Subgroup J) (i : I) :
    ((O.cycle n).level i).relIndex (K.map (diagonal n)) = (O.level i).relIndex K :=
  (Nat.card_congr (O.cycleLabels n K i)).symm

end IndexedOrbits

namespace IndexedOrbits
variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
    {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
    {Y : V → Type w} [∀ i, AddCommGroup (Y i)]
    (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))

/-- Integral normalization of the orbit list leaves the test unchanged. -/
def familyTest (H : ∀ i, (O i).orbits.GeometricTest) (i : V) :
    ((family O).place i).GeometricTest where
  keep := (H i).keep
  pull := (H i).pull
  frob := (H i).frob

end IndexedOrbits
end Langlands.Endoscopy.Weighted.LangSubgroup
