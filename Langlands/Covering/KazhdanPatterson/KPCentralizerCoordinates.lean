import Langlands.Covering.KazhdanPatterson.KPPrimaryCentralizerField
import Langlands.Covering.KazhdanPatterson.KPLeviChamberComparison
import Mathlib.LinearAlgebra.Matrix.Unique

/-! # Rational coordinates for a primary Levi unipotent orbit -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open KPLeviClass
open scoped Classical
variable {F : Type} [Field F] {r : ℕ}

namespace KPPrimaryCentralizer
variable {s : GeneralLinear r F} (T : KPPrimaryCentralizer s)

/-- Restriction of the matrix embedding to the general linear group. -/
def units : GeneralLinear T.m T.E →* GeneralLinear r F := Units.map T.embed.toMonoidHom

theorem units_injective : Function.Injective T.units :=
  fun _ _ h => Units.ext (T.injective (congrArg Units.val h))

theorem mem_range_units (g : GeneralLinear r F) :
    g ∈ Set.range T.units ↔ Commute s g := by
  constructor
  · rintro ⟨a, rfl⟩
    exact Units.ext ((T.range_iff _).mp ⟨a.val, rfl⟩).eq
  · intro h
    obtain ⟨a, ha⟩ := (T.range_iff g.val).mpr (congrArg Units.val h.eq)
    obtain ⟨b, hb⟩ := (T.range_iff (g⁻¹).val).mpr (congrArg Units.val h.inv_right.eq)
    have hab : a * b = 1 := T.injective (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
    have hba : b * a = 1 := T.injective (by rw [map_mul, ha, hb, Units.inv_mul, map_one])
    exact ⟨⟨a, b, hab, hba⟩, Units.ext ha⟩

theorem nilpotent_iff (a : GeneralLinear T.m T.E) :
    IsNilpotent ((T.units a).val - 1) ↔ IsNilpotent (a.val - 1) := by
  change IsNilpotent (T.embed a.val - 1) ↔ _
  have he : T.embed (a.val - 1) = T.embed a.val - 1 := by rw [map_sub, map_one]
  rw [← he]
  refine ⟨?_, fun h => h.map T.embed⟩
  rintro ⟨k, hk⟩
  exact ⟨k, T.injective (by rw [map_pow, hk, map_zero])⟩

end KPPrimaryCentralizer

variable [CharZero F] {B : BlockShape r}

/-- A choice of relative matrix coordinates on every block centralizer. -/
structure KPCentralizerCoordinates (B : BlockShape r) (x : B.Levi F) where
  block : ∀ i, KPPrimaryCentralizer (kpSemisimplePart (x i))

variable {x : B.Levi F}

def KPPrimaryLevi.coordinates (hx : KPPrimaryLevi B x) : KPCentralizerCoordinates B x :=
  ⟨fun i => (hx i).centralizer (B.positive i)⟩

namespace KPCentralizerCoordinates
variable (T : KPCentralizerCoordinates B x)

abbrev GroupOfPoints := ∀ i, GeneralLinear (T.block i).m (T.block i).E

def inclusion : T.GroupOfPoints →* B.Levi F where
  toFun a i := (T.block i).units (a i)
  map_one' := funext fun i => map_one (T.block i).units
  map_mul' a b := funext fun i => map_mul (T.block i).units (a i) (b i)

theorem injective : Function.Injective T.inclusion :=
  fun _ _ h => funext fun i => (T.block i).units_injective (congrFun h i)

theorem mem_range (g : B.Levi F) :
    g ∈ Set.range T.inclusion ↔ Commute (kpLeviSemisimple B x) g := by
  constructor
  · rintro ⟨a, rfl⟩
    exact funext fun i => ((T.block i).mem_range_units _ |>.mp ⟨a i, rfl⟩).eq
  · intro h
    have hi (i) := ((T.block i).mem_range_units (g i)).mpr (congrFun h.eq i)
    choose a ha using hi
    exact ⟨a, funext ha⟩

private theorem exists_unipotent : ∃ u : T.GroupOfPoints,
    T.inclusion u = fun i => kpUnipotentPart (x i) :=
  (T.mem_range _).mpr (funext fun i => (kpJordan_factors (x i)).2.1.eq)

/-- Coordinates of the unipotent part of the original element. -/
def unipotent : T.GroupOfPoints := T.exists_unipotent.choose

theorem inclusion_unipotent : T.inclusion T.unipotent = fun i => kpUnipotentPart (x i) :=
  T.exists_unipotent.choose_spec

theorem nilpotent (i) : IsNilpotent ((T.unipotent i).val - 1) := by
  apply ((T.block i).nilpotent_iff _).mp
  change IsNilpotent ((T.inclusion T.unipotent i).val - 1)
  rw [T.inclusion_unipotent]
  exact (kpJordan_factors (x i)).2.2

/-- Image of the conjugacy class under the product embedding. -/
def orbit (u : T.GroupOfPoints) : Set (B.Levi F) :=
  Set.range fun g : T.GroupOfPoints => T.inclusion (g * u * g⁻¹)

theorem orbit_eq : T.orbit T.unipotent = unipotentOrbit B x := by
  ext v
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨T.inclusion g, (T.mem_range _).mp ⟨g, rfl⟩, ?_⟩
    rw [← T.inclusion_unipotent, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rintro ⟨a, ha, hv⟩
    obtain ⟨g, rfl⟩ := (T.mem_range a).mpr ha
    refine ⟨g, ?_⟩
    change T.inclusion (g * T.unipotent * g⁻¹) = v
    rw [map_mul, map_mul, map_inv, T.inclusion_unipotent, hv, mul_inv_cancel_right]

theorem orbit_one : T.orbit 1 = {1} := by
  simp [orbit]

private theorem trivial_of_rank_one {E : Type} [Field E] {m : ℕ} (hm : m = 1)
    (u : GeneralLinear m E) (hu : IsNilpotent (u.val - 1)) : u = 1 := by
  subst m
  let e : Matrix (Fin 1) (Fin 1) E ≃+* E := Matrix.uniqueRingEquiv
  have hz : e (u.val - 1) = 0 := (hu.map e).eq_zero
  rw [map_sub, map_one, sub_eq_zero] at hz
  exact Units.ext (e.injective (hz.trans (map_one e).symm))

theorem exists_rank_gt_one (ho : unipotentOrbit B x ≠ {1}) :
    ∃ i, 1 < (T.block i).m ∧ T.unipotent i ≠ 1 := by
  by_contra! h
  have he : T.unipotent = 1 := by
    funext i
    rcases eq_or_lt_of_le (show 1 ≤ (T.block i).m from (T.block i).pos) with h1 | h1
    · exact trivial_of_rank_one h1.symm _ (T.nilpotent i)
    · exact h i h1
  exact ho (by rw [← T.orbit_eq, he, T.orbit_one])

end KPCentralizerCoordinates
end Langlands.KazhdanPatterson
