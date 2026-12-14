import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence
import Langlands.Shimura.Unitary.KottwitzGeometricDescent
import Langlands.Geometry.FormalGroup.DieudonneRationalRealization

/-! # The period integers inside the Witt vectors -/

noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open KottwitzLocal KottwitzUnramified DieudonneModule
set_option maxHeartbeats 800000
set_option quotPrecheck false

variable {p r : ℕ} [Fact p.Prime] (U : FrobeniusExtension.{0} p r)
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

theorem virtualIntegers_eq : virtualIntegers U = U.localData.Integers := by
  ext a
  exact (FrobeniusExtension.mem_integers_iff U a).symm

local instance periodFraction : IsFractionRing O J := by
  rw [virtualIntegers_eq]
  let := U.localData.valuativeRel
  infer_instance

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "Z" => (ValuativeRel.valuation (Padic p)).integer

/-- The canonical valuation integers of the base as p-adic integers. -/
def baseInteger (p : ℕ) [Fact p.Prime] : (ValuativeRel.valuation (Padic p)).integer →+* ℤ_[p] where
  toFun a := ⟨a.val, (PadicField.TopologicalData.baseInteger_mem_iff_norm_le_one a.val).mp a.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable (i : U.field.Carrier →+* FractionRing (WittVector p k))
  (hi : ∀ a : ℚ_[p], i (algebraMap ℚ_[p] U.field.Carrier a) = padicToWittFraction p k a)

include hi in
theorem map_periodInteger (a : J) (ha : a ∈ O) : i a ∈ (algebraMap W L).range := by
  rw [virtualIntegers_eq] at ha
  let := Algebra.compHom J (algebraMap Z ℚ_[p])
  have h := (U.localData.isIntegral_iff_mem_integers a).mpr ha
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply h.map_of_comp_eq ((padicToWitt p k).comp (baseInteger p)) i
  apply RingHom.ext
  intro x
  change _ = i (algebraMap ℚ_[p] J (algebraMap Z ℚ_[p] x))
  rw [hi, show algebraMap Z ℚ_[p] x = algebraMap ℤ_[p] ℚ_[p] (baseInteger p x) from rfl,
    padicToWittFraction_algebraMap]
  rfl

include hi in
theorem periodInteger_iff (a : J) :
    a ∈ Set.range (algebraMap O J) ↔ i a ∈ (algebraMap W L).range := by
  refine ⟨?_, fun ha => ?_⟩
  · rintro ⟨x,rfl⟩
    exact map_periodInteger U i hi _ x.property
  suffices a ∈ O from ⟨⟨a,this⟩,rfl⟩
  by_contra hn
  change U.embedding a ∉ geometricIntegers p at hn
  rw [mem_geometricIntegers_iff_norm_le_one, not_le] at hn
  have hne : a ≠ 0 := by rintro rfl; norm_num at hn
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt ‖U.embedding (p : J)⁻¹‖ hn
  have hx : (p : J)⁻¹ / a ^ n ∈ O := by
    change U.embedding _ ∈ geometricIntegers p
    rw [mem_geometricIntegers_iff_norm_le_one, map_div₀, map_pow, norm_div, norm_pow]
    exact div_le_one_of_le₀ hn'.le (by positivity)
  have hm := Subring.mul_mem (algebraMap W L).range (map_periodInteger U i hi _ hx)
    (Subring.pow_mem _ ha n)
  rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hne), map_inv₀, map_natCast] at hm
  obtain ⟨w,hw⟩ := hm
  apply (WittVector.irreducible p (k := k)).not_isUnit
  suffices h : (p : W) * w = 1 from ⟨⟨_, w, h, (mul_comm _ _).trans h⟩,rfl⟩
  apply IsFractionRing.injective W L
  have hp : (p : L) ≠ 0 := by
    rw [← map_natCast i, map_ne_zero_iff i i.injective]
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [map_mul, map_natCast, hw, mul_inv_cancel₀ hp, map_one]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
