import Langlands.Endoscopy.SimultaneousTransfer.RowVariation

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
open Langlands.GroupScheme LocalDuality
open scoped PointInstances

universe u w v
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

theorem Shift.reverse {r b : Z.RowAt p} {q : Regular Z.X.α} {hq : q.val ∈ Z.fiber b.index}
    {x : ℂˣ} (h : r.Shift b q hq x) : b.Shift r q ((r.same b).symm ▸ hq) x⁻¹ :=
  ⟨h.1.symm, by rw [h.2, inv_mul_cancel_left]⟩

/-- A single character acting on the relative terms of two rows. -/
def ByCharacter (r b : Z.RowAt p) (ψ : H →* ℂˣ) : Prop :=
  ∀ (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index) (a : (m).ClassKernel),
    (m).RepresentsClass q.val a → r.Shift b q hq (ψ a.val)

variable {r s b : Z.RowAt p}

theorem ByCharacter.one (b : Z.RowAt p) : b.ByCharacter b 1 :=
  fun q hq _ _ => b.shift_one q hq

theorem ByCharacter.mul {ψ χ : H →* ℂˣ} (h : r.ByCharacter s ψ) (h' : s.ByCharacter b χ) :
    r.ByCharacter b (ψ * χ) := by
  intro q hq a ha
  exact Shift.trans s b (h q ((s.same b).symm ▸ hq) a ha) (h' q hq a ha)

theorem ByCharacter.inv {ψ : H →* ℂˣ} (h : r.ByCharacter b ψ) : b.ByCharacter r ψ⁻¹ := by
  intro q hq a ha
  exact (h q (r.same b ▸ hq) a ha).reverse

end RowAt

/-- A nonempty collection of rows through the given point in which to vary factors. -/
structure RowSet (Z : LocalFamily.{u,w} F) (p : Regular Z.X.α) where
  rows : Set (Z.RowAt p)
  nonempty : rows.Nonempty

namespace RowSet
variable (U : Z.RowSet p)

private theorem dual_separates {C : Type v} [CommGroup C] [Finite C] {a : C} (ha : a ≠ 1) :
    ∃ ψ : C →* ℂˣ, ψ a ≠ 1 := by
  have : NeZero (Monoid.exponent C) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity C ℂ ha

private theorem dual_inv {C : Type v} [CommGroup C] [Finite C] (S : Submonoid (C →* ℂˣ))
    {ψ : C →* ℂˣ} (h : ψ ∈ S) : ψ⁻¹ ∈ S := by
  have : NeZero (Monoid.exponent C) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity C ℂ
  have : Finite (C →* ℂˣ) := Finite.of_injective e e.injective
  have he : ψ⁻¹ = ψ ^ (orderOf ψ - 1) := by
    refine inv_eq_of_mul_eq_one_left (b := ψ) (a := ψ ^ (orderOf ψ - 1)) ?_
    exact (pow_succ ψ (orderOf ψ - 1)).symm.trans (by
      rw [Nat.sub_add_cancel (orderOf_pos ψ), pow_orderOf_eq_one])
  rw [he]
  exact S.pow_mem h _

/-- Each starting row in the set admits a shift by this character within the set. -/
def Allows (ψ : H →* ℂˣ) : Prop :=
  ∀ b ∈ U.rows, ∃ r ∈ U.rows, r.ByCharacter b ψ

private def monoid : Submonoid (H →* ℂˣ) where
  carrier := {ψ | U.Allows ψ}
  one_mem' := fun b hb => ⟨b, hb, RowAt.ByCharacter.one b⟩
  mul_mem' := by
    intro ψ χ h k b hb
    obtain ⟨s, hs, hs'⟩ := k b hb
    obtain ⟨r, hr, hr'⟩ := h s hs
    exact ⟨r, hr, hr'.mul hs'⟩

/-- Available shifts form a subgroup by composition and finiteness. -/
def shifts : Subgroup (H →* ℂˣ) where
  __ := U.monoid
  inv_mem' := by
    intro ψ hψ
    have := (m).finite_full
    exact dual_inv U.monoid hψ

/-- It suffices that available shifts separate each nontrivial class from one. -/
def Separates : Prop := ∀ a : H, a ≠ 1 → ∃ ψ, U.Allows ψ ∧ ψ a ≠ 1

private theorem dual_top {C : Type v} [CommGroup C] [Finite C] (S : Subgroup (C →* ℂˣ))
    (h : ∀ a : C, a ≠ 1 → ∃ ψ ∈ S, ψ a ≠ 1) (χ : C →* ℂˣ) : χ ∈ S := by
  have : NeZero (Monoid.exponent C) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom C ℂ
  have hi : (e (e.symm (OrderDual.toDual S))).ofDual = S := by rw [OrderIso.apply_symm_apply]; rfl
  rw [← hi, CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
  intro a ha
  by_cases h1 : a = 1
  · rw [h1, map_one]
  obtain ⟨ψ, hψ, hn⟩ := h a h1
  exact (hn ((CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff ℂ S a).mp ha ψ hψ)).elim

variable {U}
theorem Separates.allows (h : U.Separates) (ψ : H →* ℂˣ) : U.Allows ψ := by
  have := (m).finite_full
  exact dual_top U.shifts h ψ

theorem Separates.full (h : U.Separates) : Z.FullVariation p := by
  obtain ⟨b, hb⟩ := U.nonempty
  refine ⟨b, fun ψ => ?_⟩
  obtain ⟨r, _, hr⟩ := h.allows ψ b hb
  exact ⟨r, hr⟩

variable (U) (E : (Z.X.D.model p).EnclosingTorus)

/-- Changes obtained by moving the fixed dual point of the enclosing torus. -/
def TorusShifts : Prop :=
  ∀ κ : fixedDual (torusAction F K E.T), ∀ b ∈ U.rows, ∃ r ∈ U.rows,
    ∀ (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index) (a : (m).ClassKernel),
      (m).RepresentsClass q.val a → ∀ v,
        HasTorusValue F K E.T κ (torusH1Map F K E.j a.val) v → r.Shift b q hq v

/-- The only classes left to separate are those killed in the enclosing torus. -/
def KernelSeparation : Prop :=
  ∀ a : H, torusH1Map F K E.j a = 1 → a ≠ 1 → ∃ ψ, U.Allows ψ ∧ ψ a ≠ 1

variable {U E}

theorem TorusShifts.pullback (h : U.TorusShifts E) (ψ : TorusH1 F K E.T →* ℂˣ) :
    U.Allows (ψ.comp (torusH1Map F K E.j)) := by
  obtain ⟨e, he⟩ := (torusDuality F K E.T E.maximal.1).1.2.2.2.exists
  obtain ⟨c, hc⟩ := e.surjective ψ
  obtain ⟨κ, rfl⟩ := QuotientGroup.mk_surjective c
  intro b hb
  obtain ⟨r, hr, hs⟩ := h κ b hb
  refine ⟨r, hr, fun q hq a ha => hs q hq a ha _ ((he κ _ _).mp ?_)⟩
  rw [← hc]
  rfl

theorem TorusShifts.separates_iff (h : U.TorusShifts E) :
    U.Separates ↔ U.KernelSeparation E := by
  refine ⟨fun hs a _ ha => hs a ha, fun hs a ha => ?_⟩
  by_cases hk : torusH1Map F K E.j a = 1
  · exact hs a hk ha
  have := (torusDuality F K E.T E.maximal.1).1.1
  obtain ⟨ψ, hψ⟩ := dual_separates hk
  exact ⟨_, h.pullback ψ, hψ⟩

theorem TorusShifts.characters (h : U.TorusShifts E) (hs : U.KernelSeparation E) :
    ∃ B : Z.CharacterRows.{u,w,w}, p.val ∈ Z.fiber (B.row 0) :=
  (h.separates_iff.mpr hs).full.characters

end RowSet

theorem fullVariation_iff : Z.FullVariation p ↔ ∃ U : Z.RowSet p, U.Separates := by
  refine ⟨?_, fun ⟨_, h⟩ => h.full⟩
  rintro ⟨b, hb⟩
  let U : Z.RowSet p := ⟨{r | ∃ ψ, r.ByCharacter b ψ}, ⟨b, 1, RowAt.ByCharacter.one b⟩⟩
  refine ⟨U, fun a ha => ?_⟩
  have := (m).finite_full
  obtain ⟨ψ, hψ⟩ := RowSet.dual_separates ha
  refine ⟨ψ, ?_, hψ⟩
  rintro r ⟨χ, hr⟩
  obtain ⟨s, hs⟩ := hb (ψ * χ)
  have h : s.ByCharacter b (ψ * χ) := hs
  refine ⟨s, ⟨ψ * χ, h⟩, ?_⟩
  exact (congrArg (s.ByCharacter r) (mul_inv_cancel_right ψ χ)).mp
    (h.mul (RowAt.ByCharacter.inv hr))

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
