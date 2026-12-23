import Langlands.Endoscopy.SimultaneousTransfer.TorusConjugators
import Langlands.Endoscopy.SimultaneousTransfer.RowSeparation

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme LocalDuality StableRepresentatives
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  {p : Regular Z.X.α}

local notation "K" => AlgebraicClosure F
local notation "m" => Z.X.D.model p
local notation "H" => TorusH1 F K (RegularModel.full (m))

namespace RowAt

/-- The value at `q` relative to the base point of the row. -/
def relativeFactor (b : Z.RowAt p) (q : Regular Z.X.α) : ℂ :=
  Z.factor b.index q * (Z.factor b.index p)⁻¹

omit [CharZero F] in
theorem relativeFactor_ne_zero (b : Z.RowAt p) {q : Regular Z.X.α}
    (hq : q.val ∈ Z.fiber b.index) : b.relativeFactor q ≠ 0 := by
  unfold relativeFactor factor NormData.extend
  rw [dite_eq_left hq, dite_eq_left b.mem]
  exact mul_ne_zero (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _))

theorem Shift.relative_ne_iff {r b : Z.RowAt p} {q : Regular Z.X.α}
    {hq : q.val ∈ Z.fiber b.index} {v : ℂˣ} (h : r.Shift b q hq v) :
    r.relativeFactor q ≠ b.relativeFactor q ↔ v ≠ 1 := by
  have he : r.relativeFactor q = v.val * b.relativeFactor q := h.ratio_eq
  rw [he]
  refine not_congr ⟨fun hv => Units.ext ?_, ?_⟩
  · apply mul_right_cancel₀ (b.relativeFactor_ne_zero hq)
    rw [hv, Units.val_one, one_mul]
  · rintro rfl
    rw [Units.val_one, one_mul]

theorem geometric_mem (b : Z.RowAt p) {q : rationalPoints Z.X.G}
    (h : geometricConjugate Z.X.α p.val q) : q ∈ Z.fiber b.index := by
  rw [show Z.fiber b.index = _ from NormData.locus_eq_geometric _ _ b.index.2 b.mem]
  exact h

end RowAt

namespace RowSet
variable (U : Z.RowSet p) (E : (Z.X.D.model p).EnclosingTorus)

/-- A shift available throughout the set changes the relative factor at
this rational point. The shift may depend on the point. -/
def OrbitSeparation : Prop :=
  ∀ q : Regular Z.X.α, q.val ∈ E.orbit → (¬ ∃ g, (rationalTwist Z.X.α).conj g p.val = q.val) →
    ∃ ψ : H →* ℂˣ, ∀ b ∈ U.rows, ∃ r ∈ U.rows,
      r.ByCharacter b ψ ∧ r.relativeFactor q ≠ b.relativeFactor q

theorem kernelSeparation_iff : U.KernelSeparation E ↔ U.OrbitSeparation E := by
  constructor
  · intro hs q hq hn
    obtain ⟨t, ht⟩ := hq
    have hg := (geometricConjugate_iff Z.X.α p.val q.val).mpr ⟨_, ht⟩
    obtain ⟨a, ha⟩ := (m).exists_class hg
    obtain ⟨ψ, hψ, hx⟩ := hs a.val (E.trivial_of_mem ha ⟨t, ht⟩) (mt ha.iff_neutral.mp hn)
    refine ⟨ψ, fun b hb => ?_⟩
    obtain ⟨r, hr, hs⟩ := hψ b hb
    exact ⟨r, hr, hs, (hs q (b.geometric_mem hg) a ha).relative_ne_iff.mpr hx⟩
  · intro hs a hk hn
    obtain ⟨c, hc, q, hq, ha⟩ := E.exists_mem a hk
    obtain ⟨b, hb⟩ := U.nonempty
    have hrep := ha
    obtain ⟨x, _, hx, _⟩ := ha
    have hq' := b.geometric_mem ((geometricConjugate_iff Z.X.α p.val q).mpr ⟨x, hx⟩)
    let y : Regular Z.X.α := ⟨q, hq'.2.1⟩
    have hc' : c.val ≠ (1 : H) := fun h => hn (hc.symm.trans h)
    obtain ⟨ψ, hψ⟩ := hs y hq (mt hrep.iff_neutral.mpr hc')
    refine ⟨ψ, fun b' hb' => ?_, ?_⟩
    · obtain ⟨r, hr, hr', _⟩ := hψ b' hb'
      exact ⟨r, hr, hr'⟩
    · obtain ⟨r, _, hr, hne⟩ := hψ b hb
      rw [← hc]
      exact (hr y hq' c hrep).relative_ne_iff.mp hne

variable {U E}

theorem Separates.torusShifts (h : U.Separates) (E : (Z.X.D.model p).EnclosingTorus) :
    U.TorusShifts E := by
  intro κ b hb
  obtain ⟨e, he⟩ := (torusDuality F K E.T E.maximal.1).1.2.2.2.exists
  obtain ⟨r, hr, hs⟩ := h.allows ((e (QuotientGroup.mk κ)).comp (torusH1Map F K E.j)) b hb
  refine ⟨r, hr, fun q hq a ha v hv => ?_⟩
  rw [← (he κ _ v).mpr hv]
  exact hs q hq a ha

theorem separates_iff (U : Z.RowSet p) (E : (Z.X.D.model p).EnclosingTorus) :
    U.Separates ↔ U.TorusShifts E ∧ U.OrbitSeparation E := by
  rw [← kernelSeparation_iff]
  exact ⟨fun h => ⟨h.torusShifts E, (h.torusShifts E).separates_iff.mp h⟩,
    fun h => h.1.separates_iff.mpr h.2⟩

end RowSet

theorem fullVariation_iff_orbit (E : (Z.X.D.model p).EnclosingTorus) :
    Z.FullVariation p ↔ ∃ U : Z.RowSet p, U.TorusShifts E ∧ U.OrbitSeparation E := by
  rw [fullVariation_iff]
  exact exists_congr fun U => U.separates_iff E

theorem characters_of_orbits (h : ∀ p ∈ Z.essential, ∃ (E : (Z.X.D.model p).EnclosingTorus)
    (U : Z.RowSet p), U.TorusShifts E ∧ U.OrbitSeparation E) :
    ∀ p ∈ Z.essential, ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0) := by
  intro p hp
  obtain ⟨E, hE⟩ := h p hp
  exact ((fullVariation_iff_orbit E).mpr hE).characters

theorem blocks_of_orbits (h : ∀ p ∈ Z.essential, ∃ (E : (Z.X.D.model p).EnclosingTorus)
    (U : Z.RowSet p), U.TorusShifts E ∧ U.OrbitSeparation E) : Z.Blocks :=
  Z.blocks_of_characterRows (characters_of_orbits h)

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
