import Langlands.Covering.KazhdanPatterson.KPRegularCell
import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.Covering.KazhdanPatterson.KPStarPullbackMatching
import Langlands.Representation.Jacquet.SlopeDiscriminant

/-! # Matching regular elementary tests at diagonal reduction level -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Hecke.TestFunction Jacquet HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open scoped commutatorElement
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "B" => singletons (r + 1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "T" => Fin (r + 1) → Fˣ

/-- The Weyl factor is constant on a strict diagonal double coset. -/
theorem kpRegularCell_weyl {a : T} (ha : StrictMono (fun i => v (a i : F)))
    {x : G} (hx : x ∈ kpRegularCell a) :
    kpWeylDiscriminantFactor x = kpWeylDiscriminantFactor (diagonalUnits a) := by
  obtain ⟨k, _, b, hb, rfl⟩ := (mem_kpRegularCell_iff ha).mp hx
  rw [kpWeylDiscriminantFactor_conj, kpWeylDiscriminantFactor, kpWeylDiscriminantFactor,
    weylDiscriminant_diagonalUnits, weylDiscriminant_diagonalUnits]
  apply congrArg Real.sqrt
  apply residueNormalizedAbsoluteValue_eq_of_valuation_eq
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl ?_
  rintro ⟨i,j⟩ hij
  have h : i ≠ j := (Finset.mem_offDiag.mp hij).2.2
  have hm : StrictMono (fun i => v (b i : F)) := fun i j h => by simpa only [hb] using ha h
  rcases h.lt_or_gt with h|h
  · rw [valuation_one_sub_div_of_lt (b j).ne_zero (hm h),
      valuation_one_sub_div_of_lt (a j).ne_zero (ha h)]
  · rw [valuation_one_sub_div_of_gt (b j).ne_zero (hm h),
      valuation_one_sub_div_of_gt (a j).ne_zero (ha h), map_div₀, map_div₀, hb, hb]

section Group
variable {L A : Type*} [Group L] [CommGroup A]

/-- The odd power lift is multiplicative on commuting pairs downstairs. -/
theorem kpNthPowerLift_mul_of_odd (σ : CentralTwoCocycle L A) (ho : Odd n)
    (hA : ∀ a : A, a ^ n = 1) {x y : L} (h : Commute x y) :
    kpNthPowerLift σ n (x * y) = kpNthPowerLift σ n x * kpNthPowerLift σ n y := by
  let u := sectionMap σ x
  let w := sectionMap σ y
  have hk : projection σ ⁅u, w⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact h
  obtain ⟨m, hm⟩ := ho
  have he : n.choose 2 = n * m := by
    rw [Nat.choose_two_right, show n - 1 = 2 * m by omega,
      show n * (2 * m) = 2 * (n * m) by ring, Nat.mul_div_cancel_left _ two_pos]
  have hp := mul_pow_mul_commutatorElement_pow_choose (σ.ker_projection_le_center hk) n
  rw [he, pow_mul, σ.ker_projection_pow n hA _ hk, one_pow, mul_one,
    pow_eq_kpNthPowerLift σ hA (u * w), map_mul] at hp
  exact hp
end Group

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))

/-- The covering double coset formed with the split lift of the diagonal reduction subgroup. -/
def kpCoveredRegularCell (a : T) : Set σ.Extension :=
  DoubleCoset.doubleCoset (kpNthPowerLift σ n (diagonalUnits a)) (D.liftSubgroup I) (D.liftSubgroup I)

theorem kpCoveredRegularCell_projection {a : T} {z : σ.Extension}
    (hz : z ∈ kpCoveredRegularCell σ D a) : projection σ z ∈ kpRegularCell (a ^ n) := by
  obtain ⟨l, hl, w, hw, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hz
  exact (mem_doubleCosetSet _ _ _).mpr ⟨_, D.projection_mem_of_mem_liftSubgroup I hl,
    _, D.projection_mem_of_mem_liftSubgroup I hw, by
      rw [map_mul, map_mul, projection_kpNthPowerLift, map_pow]⟩

theorem kpNthPowerLift_mem_regularCell (ho : Odd n) (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    {a : T} (ha : StrictMono (fun i => v (a i : F))) {x : G} :
    kpNthPowerLift σ n x ∈ kpCoveredRegularCell σ D a ↔ x ∈ kpRegularCell a := by
  constructor
  · intro h
    have he := kpCoveredRegularCell_projection σ D h
    rw [projection_kpNthPowerLift] at he
    exact (pow_mem_kpRegularCell_iff ha ho.pos).mp he
  intro hx
  obtain ⟨k, hk, b, hb, rfl⟩ := (mem_kpRegularCell_iff ha).mp hx
  have hu : diagonalUnits (a⁻¹ * b) ∈ I := by
    apply kpRegularCell_diagonal_unit
    intro j
    rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      hb, inv_mul_cancel₀ (valuation_pos v (a j)).ne']
  have hA (u : rootsOfUnity n F) : u ^ n = 1 := Subtype.ext u.property
  obtain ⟨p,hp,ep⟩ := D.exists_projection_eq_of_mem I hD hk
  obtain ⟨q,hq,eq⟩ := D.exists_projection_eq_of_mem I hD hu
  have hc : Commute (diagonalUnits a) (diagonalUnits (a⁻¹ * b)) :=
    (Commute.all a (a⁻¹ * b)).map diagonalUnits
  have ht := kpNthPowerLift_mul_of_odd σ ho hA hc
  rw [← map_mul, mul_inv_cancel_left, ← eq, ← pow_eq_kpNthPowerLift σ hA] at ht
  have hy := kpNthPowerLift_conj σ hA p⁻¹ (diagonalUnits b)
  rw [map_inv, ep, inv_inv, inv_inv, ht] at hy
  exact DoubleCoset.mem_doubleCoset.mpr ⟨_, inv_mem hp, _, mul_mem (pow_mem hq n) hp,
    by rw [hy]; simp only [mul_assoc]⟩

/-- Divide the compact cell indicator by its constant Weyl factor. -/
def kpRegularCellTest (a : T) : SchwartzBruhat G :=
  (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ)⁻¹ •
    doubleCosetIndicator I ((B).isCompact_leviCongruenceOpenSubgroup F) (diagonalUnits a)

/-- The corresponding test on the split double coset, before projection
onto a coefficient character. -/
def kpCoveredRegularCellTest (a : T) : letI := D.topology; SchwartzBruhat σ.Extension := by
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  exact (kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) : ℂ)⁻¹ •
    doubleCosetIndicator (D.liftOpenSubgroup I)
      (D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F))
      (kpNthPowerLift σ n (diagonalUnits a))

/-- For odd degree, both corrections to the raw power lift are trivial. -/
theorem kpTwistedStarMap_eq_power_of_odd (hn : (n : F) ≠ 0) (ho : Odd n)
    (κ : CentralTwoCocycle G (rootsOfUnity n F)) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (c : ℤ) (x : G) : kpTwistedStarMap hn κ H c x =
      kpNthPowerLift (κ.pointwiseMul (determinantTwist H c)) n x := by
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨m, hm⟩ := ho
  have he : n * (n - 1) / 2 = n * m := by
    rw [show n - 1 = 2 * m by omega, show n * (2 * m) = 2 * (n * m) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [kpTwistedStarMap, kpDeterminantStarCorrection, he, Nat.cast_mul,
    show -(c * ((n : ℤ) * (m : ℤ))) = (n : ℤ) * (-(c * (m : ℤ))) by ring,
    zpow_mul, zpow_natCast, hA, one_zpow, map_one, one_mul, kpStarMap,
    dite_eq_right (Nat.not_even_iff_odd.mpr ⟨m, hm⟩)]

theorem kpRegularCellTest_normalized {a : T} (ha : StrictMono (fun i => v (a i : F)))
    (x : G) : (kpWeylDiscriminantFactor x : ℂ) * kpRegularCellTest a x =
      (kpRegularCell a).indicator (fun _ => (1 : ℂ)) x := by
  change _ * ((kpWeylDiscriminantFactor (diagonalUnits a) : ℂ)⁻¹ *
    (kpRegularCell a).indicator (fun _ => (1 : ℂ)) x) = _
  by_cases hx : x ∈ kpRegularCell a
  · rw [← kpRegularCell_weyl ha hx,
      mul_inv_cancel_left₀ (kpWeylFactor_regular (kpRegularCell_regular ha hx)).1]
  rw [Set.indicator_of_notMem hx, mul_zero, mul_zero]

theorem kpCoveredRegularCellTest_normalized (ho : Odd n) (hD : (I).toSubgroup ≤ D.base.toSubgroup)
    {a : T} (ha : StrictMono (fun i => v (a i : F))) (x : G) :
    letI := D.topology
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) * kpCoveredRegularCellTest σ D a (kpNthPowerLift σ n x) =
      (kpRegularCell a).indicator (fun _ => (1 : ℂ)) x := by
  change _ * ((kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) : ℂ)⁻¹ *
    (kpCoveredRegularCell σ D a).indicator (fun _ => (1 : ℂ)) (kpNthPowerLift σ n x)) = _
  have he := kpNthPowerLift_mem_regularCell σ D ho hD ha (x := x)
  by_cases hx : x ∈ kpRegularCell a
  · have hp := (pow_mem_kpRegularCell_iff ha ho.pos).mpr hx
    have hs : StrictMono (fun i => v ((a ^ n) i : F)) := by
      intro i j hij
      simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
      exact pow_lt_pow_left₀ (ha hij) zero_le ho.pos.ne'
    rw [← kpRegularCell_weyl hs hp,
      mul_inv_cancel_left₀ (kpWeylFactor_regular (kpRegularCell_regular hs hp)).1,
      Set.indicator_of_mem (he.mpr hx), Set.indicator_of_mem hx]
  rw [Set.indicator_of_notMem (mt he.mp hx), Set.indicator_of_notMem hx, mul_zero, mul_zero]

/-- The normalized indicators satisfy the orbital identity on every regular power. -/
theorem kpRegularCellMatch (hn : (n : F) ≠ 0) (ho : Odd n)
    (κ : CentralTwoCocycle G (rootsOfUnity n F)) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (c : ℤ) (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    letI := D.topology
    KPStarOrbitalMatch hn κ H c (kpRegularCellTest a) (kpCoveredRegularCellTest _ D a) := by
  let _ := D.topology
  apply kpHeckeIntegralIdentity_of_pointwise
  intro x _
  rw [kpTwistedStarMap_eq_power_of_odd hn ho, kpRegularCellTest_normalized ha]
  exact kpCoveredRegularCellTest_normalized _ D ho hD ha x

end Langlands.KazhdanPatterson
