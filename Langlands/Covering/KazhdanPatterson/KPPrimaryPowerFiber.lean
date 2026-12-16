import Langlands.Covering.KazhdanPatterson.KPPrimaryMatrix
import Langlands.Covering.KazhdanPatterson.KPGoodPowerSupport

/-! # The primary part of a power fiber on rational conjugacy classes -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarEmbedding)
open _root_.Algebra JacquetLanglands BaseChange
open scoped Classical
open private pow_root_scalar_mul from Langlands.Covering.KazhdanPatterson.KPTraceEllipticPower

variable {F : Type*} [Field F] {r n : ℕ} {c : ℤ}

/-- Classes above a fixed power that have a primary representative. -/
def primaryPowerClassFiber (n : ℕ) (g : GeneralLinear r F) :=
  {D : powerClassFiber n g // ∃ x : GeneralLinear r F, ConjClasses.mk x = D.val ∧ KPPrimary x}

variable [CharZero F] [NeZero n]
  (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
  {x y : GeneralLinear r F}

include hr hζ h1 in
/-- A primary matrix can be recovered polynomially from its power. -/
theorem KPPrimary.mem_power_adjoin (hx : KPPrimary x) : x.val ∈ F[(x ^ n).val] := by
  obtain ⟨w, hw, hm, _⟩ := ((kpCharpolyPower_iff_gl_pow h1 _).mpr ⟨x, rfl⟩).exists_root
  obtain ⟨a, ha⟩ := hx.scalar_mul_of_polynomial hr hζ hm hw
  exact (congrArg Units.val ha) ▸ (show (scalar a.val * w).val ∈ F[(x ^ n).val] from
    mul_mem ((F[(x ^ n).val]).algebraMap_mem a.val.val) hm)

include hr hζ h1 in
theorem KPPrimary.commute_of_commute_pow (hx : KPPrimary x) (hy : Commute y (x ^ n)) :
    Commute y x := by
  exact Units.ext (commute_of_mem_adjoin_singleton_of_commute (hx.mem_power_adjoin hr hζ h1)
    (show Commute y.val (x ^ n).val from congrArg Units.val hy.eq)).eq

include hr hζ h1 in
/-- The power map on primary classes is injective up to scalar roots of unity. -/
theorem KPPrimary.isConj_pow_iff (hx : KPPrimary x) (hy : KPPrimary y) :
    IsConj (y ^ n) (x ^ n) ↔ ∃ a : rootsOfUnity n F, IsConj y (scalar a.val * x) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := isConj_iff.mp h
    have he : x ^ n = (u * y * u⁻¹) ^ n := by rw [conj_pow, hu]
    obtain ⟨a, ha⟩ := (hy.conj u).scalar_mul_of_polynomial hr hζ
      (y := x) (by rw [← he]; exact hx.mem_power_adjoin hr hζ h1) he
    exact ⟨a, isConj_iff.mpr ⟨u, ha.symm⟩⟩
  · rintro ⟨a, h⟩
    simpa only [pow_root_scalar_mul] using h.pow n

include hr hζ h1 in
theorem KPPrimary.rootScalar_injective (hx : KPPrimary x) :
    Function.Injective (rootScalarClass (n := n) x) := by
  intro a b hab
  have he : ConjClasses.mk (scalar a.val * x) = ConjClasses.mk (scalar b.val * x) :=
    congrArg Subtype.val hab
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he)
  have hp := congrArg (fun z => z ^ n) hu
  rw [conj_pow, pow_root_scalar_mul, pow_root_scalar_mul] at hp
  have hux : Commute u x := hx.commute_of_commute_pow hr hζ h1 (mul_inv_eq_iff_eq_mul.mp hp)
  have hc : Commute u (scalar a.val * x) :=
    (show Commute (scalar a.val) u from Matrix.GeneralLinearGroup.scalar_commute _ _).symm.mul_right hux
  rw [hc.eq, mul_inv_cancel_right] at hu
  exact Subtype.ext ((scalarEmbedding hr).injective (mul_right_cancel hu))

include hr hζ h1 in
theorem KPPrimary.rootScalar_mem_range (hx : KPPrimary x) (D : powerClassFiber n (x ^ n))
    (hd : ∃ y : GeneralLinear r F, ConjClasses.mk y = D.val ∧ KPPrimary y) :
    D ∈ Set.range (rootScalarClass (n := n) x) := by
  obtain ⟨y, hy, hp⟩ := hd
  obtain ⟨z, hz, h⟩ := D.property
  have he := ConjClasses.mk_eq_mk_iff_isConj.mp (hy.trans hz.symm)
  obtain ⟨a, ha⟩ := (hx.isConj_pow_iff hr hζ h1 hp).mp ((he.pow n).trans h)
  exact ⟨a, Subtype.ext ((ConjClasses.mk_eq_mk_iff_isConj.mpr ha).symm.trans hy)⟩

/-- Exact parametrization of the primary part of the fiber. -/
def KPPrimary.powerClassEquiv (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) (hx : KPPrimary x) :
    rootsOfUnity n F ≃ primaryPowerClassFiber n (x ^ n) := by
  let f : rootsOfUnity n F → primaryPowerClassFiber n (x ^ n) :=
    fun a => ⟨rootScalarClass x a, _, rfl, hx.scalar_mul a.val⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => hx.rootScalar_injective hr hζ h1
    (congrArg Subtype.val h), ?_⟩
  rintro ⟨D, hd⟩
  obtain ⟨a, ha⟩ := hx.rootScalar_mem_range hr hζ h1 D hd
  exact ⟨a, Subtype.ext ha⟩

include hr hζ h1 in
theorem KPPrimary.card_powerClass (hx : KPPrimary x) :
    Nat.card (primaryPowerClassFiber n (x ^ n)) = n := by
  rw [← Nat.card_congr (hx.powerClassEquiv hr hζ h1)]
  obtain ⟨ζ, hζ⟩ := hζ
  exact (isPrimitiveRoot_of_mem_primitiveRoots hζ).card_rootsOfUnity

include hr hζ h1 in
/-- Restrict the complete fiber sum to scalar translates using primary support. -/
theorem KPPrimary.tsum_powerClass (hx : KPPrimary x)
    (f : ConjClasses (GeneralLinear r F) → ℂ)
    (hs : ∀ y, f (ConjClasses.mk y) ≠ 0 → KPPrimary y) :
    ∑' D : powerClassFiber n (x ^ n), f D.val =
      ∑' a : rootsOfUnity n F, f (ConjClasses.mk (scalar a.val * x)) := by
  symm
  apply (hx.rootScalar_injective hr hζ h1).tsum_eq (f := fun D => f D.val)
  rintro ⟨D, y, rfl, hy⟩ h
  exact hx.rootScalar_mem_range hr hζ h1 _ ⟨y, rfl, hs y h⟩

namespace KPTraceCoverData
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {hμ : (primitiveRoots n K).Nonempty}
  (C : KPTraceCoverData hμ r c)
local notation "P" => kpNumberFieldAdelicProjection C.datum

theorem primary_good_iff (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c) (g : GeneralLinear r K) :
    KPPrimary g ∧ IsGoodCoverElement P (C.rationalLift g) ↔
      ∃ x : GeneralLinear r K, x ^ n = g ∧ KPPrimary x := by
  constructor
  · rintro ⟨hg, hgood⟩
    obtain ⟨x, hx, hm, _⟩ := (C.charpolyPower_of_good hr h1 g hgood).exists_root
    exact ⟨x, hx, hg.of_mem hm⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨hx.pow n, (C.good_iff_pow hr h1 _).mpr ⟨x, rfl⟩⟩

/-- Comparison after summation over the scalar translates of a primary root.
Nonprimary roots of a primary power are allowed and carry zero weight. -/
theorem hasSum_primary_of_power (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (f g : ConjClasses (GeneralLinear r K) → ℂ) {z : ℂ} (hf : HasSum f z)
    (hs : ∀ x, f (ConjClasses.mk x) ≠ 0 → KPPrimary x)
    (ht : ∀ y, g (ConjClasses.mk y) ≠ 0 → KPPrimary y ∧ IsGoodCoverElement P (C.rationalLift y))
    (hm : ∀ x : GeneralLinear r K, KPPrimary x →
      ∑' a : rootsOfUnity n K, f (ConjClasses.mk (scalar a.val * x)) = g (ConjClasses.mk (x ^ n))) :
    HasSum g z := by
  apply hasSum_of_powerClassFiber n f g hf
  intro y
  by_cases hy : ∃ x : GeneralLinear r K, x ^ n = y ∧ KPPrimary x
  · obtain ⟨x, rfl, hx⟩ := hy
    exact (hx.tsum_powerClass (by omega) hμ h1 f hs).trans (hm x hx)
  · have hzero : g (ConjClasses.mk y) = 0 := by
      by_contra h
      exact hy ((C.primary_good_iff hr h1 y).mp (ht y h))
    rw [hzero]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    rintro ⟨D, x, rfl, hx⟩
    by_contra hn
    obtain ⟨u, hu⟩ := isConj_iff.mp hx
    exact hy ⟨u * x * u⁻¹, by rw [conj_pow, hu], (hs x hn).conj u⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
