import Langlands.Covering.KazhdanPatterson.KPLeviPowerRestriction
import Langlands.Covering.KazhdanPatterson.KPUnitOrbitalSupport
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex

/-! # Scalar correction at a finite place of a Levi block -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Global GeneralLinear NumberField IsDedekindDomain KTheory
open NormalizedTwoCocycle.Extension (projection sectionMap)
open GlobalClassFieldTheory.Reciprocity
open private scalar_mem_integral_of_unit from Langlands.Covering.KazhdanPatterson.KPUnitOrbitalSupport
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => C.datum.localCocycle (.inl v)
local notation "N" => C.localFinitePower (.inl v)
local notation "L" => C.datum.liftedLevel (.inl v)

/-- The determinant-power condition is open on the finite local cover. -/
def finitePowerOpen : letI := C.topology; OpenSubgroup (σ).Extension :=
  letI := C.topology
  letI : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K _).injective
  (determinantPowerOpenSubgroup n (F := Fv) (Nat.cast_ne_zero.mpr (NeZero.ne n)) (r+1)).comap
    (projection σ) (C.proj (.inl v)).continuous

@[simp] theorem finitePowerOpen_toSubgroup :
    letI := C.topology
    (C.finitePowerOpen v).toSubgroup = N := rfl

/-- Lift the Bézout correction with trivial coefficient, so that it also
preserves the preferred splitting at the integral level. -/
def localCorrection (x : (σ).Extension) : (σ).Extension :=
  sectionMap σ (scalar (determinant x.right ^ n.gcdB (r+1)))

theorem localCorrection_commute (x : (σ).Extension) (y : N) :
    Commute (C.localCorrection v x) y.val :=
  C.local_scalar_commute (.inl v) _ _ (determinant x.right ^ n.gcdB (r+1)) rfl y.property

theorem localCorrection_mem_power (hc : n.Coprime (r+1)) (x : (σ).Extension) :
    (C.localCorrection v x)⁻¹ * x ∈ N := by
  change projection σ _ ∈ determinantPowerSubgroup n (r+1) (placeCompletion K (Sum.inl v))
  rw [map_mul,map_inv,mem_determinantPowerSubgroup]
  refine ⟨determinant x.right ^ n.gcdA (r+1),?_⟩
  rw [map_mul,map_inv,mul_comm]
  change _ = determinant x.right * (determinant (scalar (determinant x.right ^ n.gcdB (r+1)) : GeneralLinear (r+1) (placeCompletion K (Sum.inl v))))⁻¹
  rw [determinant_scalar_eq_pow]
  exact IsKPLeviPowerMap.correction hc _

theorem localCorrection_mem_level (x : (σ).Extension) (hx : x ∈ L) :
    C.localCorrection v x ∈ L := by
  have hh := ((C.datum.mem_liftedLevel_iff (.inl v) x).mp hx).2
  refine (C.datum.mem_liftedLevel_iff _ _).mpr ⟨rfl,?_⟩
  change scalar (determinant x.right ^ n.gcdB (r+1)) ∈ _
  by_cases hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n
  · simp only [adelicTameLinearLevel, ite_eq_left hv] at hh ⊢
    exact scalar_mem_integral_of_unit _ (Subgroup.zpow_mem _ (determinant_mem_unitSubgroup _ hh) _)
  · simp only [adelicTameLinearLevel, ite_eq_right hv, Subgroup.mem_bot] at hh ⊢
    rw [hh,map_one,one_zpow,map_one]

theorem localFinitePower_factor (hc : n.Coprime (r+1)) : IsCentralizerFactor (N).subtype := by
  intro x
  exact ⟨C.localCorrection v x,C.localCorrection_commute v x,⟨_,C.localCorrection_mem_power v hc x⟩,
    (mul_inv_cancel_left _ _).symm⟩

theorem localFinitePower_levelCorrection (hc : n.Coprime (r+1)) :
    HasLevelCorrection (N).subtype L := by
  intro x hx
  exact ⟨C.localCorrection v x,C.localCorrection_mem_level v x hx,C.localCorrection_commute v x,
    ⟨_,C.localCorrection_mem_power v hc x⟩,(mul_inv_cancel_left _ _).symm⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
