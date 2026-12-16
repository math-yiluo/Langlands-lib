import Langlands.Covering.KazhdanPatterson.KPCellLattice
import Langlands.Covering.KazhdanPatterson.KPDiagonalStarSign

/-! # Regular elementary matching with the diagonal power section -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Hecke.TestFunction HarmonicAnalysis HarmonicAnalysis.Distribution CharZeroLocalField
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap inl projection_inl)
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

/-- The coefficient relating the raw power of a diagonal section to the section
of the powered diagonal. -/
def kpSectionCellCoefficient (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (a : T) :
    rootsOfUnity n F := torusPairing H c a a ^ n.choose 2

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hσ in
theorem kpSectionCellCoefficient_mul (a : T) :
    inl σ (kpSectionCellCoefficient H c a) * sectionMap σ (diagonalUnits (a ^ n)) =
      kpNthPowerLift σ n (diagonalUnits a) :=
  (sectionMap_diagonalUnits_pow σ H c hσ a n).symm

theorem kpCellLevel_le_base {hn : (n : F) ≠ 0} (hD : IsKPNormalizedIntegralSplitData σ D hn) :
    (I).toSubgroup ≤ D.base.toSubgroup := by
  rw [hD.1]
  intro x hx
  have hx' := (singletons (r+1)).leviCongruenceSubgroup_le_integral F hx
  rw [Conductor.principalLevelSubgroup_zero, Conductor.mem_integralSubgroup,
    ← GeneralLinearGroup.mem_integralSubgroup] at hx'
  exact hx'

include hσ in
theorem kpSectionCell_mem {hn : (n : F) ≠ 0} (hD : IsKPNormalizedIntegralSplitData σ D hn)
    {a b : T} (hb : ∀ i, v (b i : F) = v (a i : F)) {k : G} (hk : k ∈ I) :
    inl σ (kpSectionCellCoefficient H c a) *
      ((sectionMap σ k)⁻¹ * sectionMap σ (diagonalUnits (b ^ n)) * sectionMap σ k) ∈
        kpCoveredRegularCell σ D a := by
  let u := a⁻¹ * b
  have hu (i) : v (u i : F) = 1 := by
    simp only [u, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, map_mul,
      map_inv₀, hb, inv_mul_cancel₀ (valuation_pos v (a i)).ne']
  have hs : sectionMap σ (diagonalUnits (u ^ n)) ∈ D.liftSubgroup I := by
    rw [D.mem_liftSubgroup_iff, projection_sectionMap]
    refine ⟨sectionMap_diagonalUnits_mem_range σ D hn hD (fun i =>
      pow_mem ((mem_unitGroup_iff_valuation _).mpr (hu i)) n), ?_⟩
    rw [map_pow]
    exact pow_mem (kpRegularCell_diagonal_unit u hu) _
  have hA (z : rootsOfUnity n F) : z ^ n = 1 := Subtype.ext z.property
  have he : sectionMap σ (diagonalUnits (b ^ n)) =
      sectionMap σ (diagonalUnits (a ^ n)) * sectionMap σ (diagonalUnits (u ^ n)) := by
    change kpSphericalDiagonalLift H c hA hσ b =
      kpSphericalDiagonalLift H c hA hσ a * kpSphericalDiagonalLift H c hA hσ u
    rw [← map_mul, mul_inv_cancel_left]
  obtain ⟨p,hp,ep⟩ := D.exists_projection_eq_of_mem I (kpCellLevel_le_base σ D hD) hk
  rw [← ep, sectionMap_inv_mul_mul_eq_of_projection, he]
  apply DoubleCoset.mem_doubleCoset.mpr
  refine ⟨_, inv_mem hp, _, mul_mem hs hp, ?_⟩
  have hc := Subgroup.mem_center_iff.mp (σ.inl_mem_center (kpSectionCellCoefficient H c a)) p⁻¹
  rw [← kpSectionCellCoefficient_mul σ H c hσ]
  simp only [mul_assoc]
  rw [← mul_assoc, ← hc, mul_assoc]

variable [Fintype (rootsOfUnity n F)] (ε : rootsOfUnity n F →* ℂˣ)

/-- The projected cell test based at the section of the powered diagonal. -/
def kpSectionCellTest (a : T) : letI := D.topology; SchwartzBruhat σ.Extension := by
  letI := D.topology
  exact (((ε (kpSectionCellCoefficient H c a))⁻¹ : ℂˣ) : ℂ) • kpProjectedRegularCellTest σ D ε a

theorem kpSectionCellTest_anti (a : T) : letI := D.topology
    IsAntiGenuine (inl σ) ε (kpSectionCellTest σ D H c ε a) := by
  let _ := D.topology
  intro z x
  change _ * kpProjectedRegularCellTest σ D ε a _ = _ * (_ * kpProjectedRegularCellTest σ D ε a x)
  rw [kpProjectedRegularCellTest_anti σ D ε a z x, mul_left_comm]

section Match
variable [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (κ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hκ : ∀ a b : Fin (r + 1) → Fˣ, κ (diagonalUnits a, diagonalUnits b) = torusPairing H 0 a b)
local notation "S" => κ.pointwiseMul (determinantTwist H c)
variable (E : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c)))) (hE : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist H c)) E hn)
  (hnp : n.Coprime (residueChar F))

omit [Fintype (rootsOfUnity n F)] in
include hH hκ hE hnp in
theorem kpSectionCell_translate {a : T} (ha : StrictMono (fun i => v (a i : F)))
    (x : G) (z : rootsOfUnity n F) :
    inl S z * kpTwistedStarMap hn κ H c x ∈ kpCoveredRegularCell S E a ↔
      z = kpSectionCellCoefficient H c a ∧ x ∈ kpRegularCell a := by
  have hσ' (t u : T) : S (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  have hm (hx : x ∈ kpRegularCell a) :
      inl S (kpSectionCellCoefficient H c a) * kpTwistedStarMap hn κ H c x ∈
        kpCoveredRegularCell S E a := by
    obtain ⟨k,hk,b,hb,rfl⟩ := (mem_kpRegularCell_iff ha).mp hx
    have hi : Function.Injective (b ^ n) := by
      apply Function.Injective.of_comp (f := fun t : Fˣ => v (t : F))
      apply StrictMono.injective
      intro i j hij
      simp only [Function.comp_apply, Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow, hb]
      exact pow_lt_pow_left₀ (ha hij) zero_le (NeZero.ne n)
    rw [kpTwistedStarMap_conj, kpTwistedStarMap_diagonalUnits hn hζ
      (fun z => Subtype.ext z.property) κ H c hH hκ b hi]
    exact kpSectionCell_mem S E H c hσ' hE hb hk
  constructor
  · intro h
    have hp := kpCoveredRegularCell_projection S E h
    rw [map_mul, projection_inl, one_mul, projection_kpTwistedStarMap] at hp
    have hx := (pow_mem_kpRegularCell_iff ha (NeZero.pos n)).mp hp
    have he := kpCoveredRegularCell_injOn S E (kpCellLevel_le_base S E hE) hnp a h (hm hx)
      (by rw [map_mul, map_mul, projection_inl, projection_inl])
    exact ⟨NormalizedTwoCocycle.Extension.inl_injective S (mul_right_cancel he), hx⟩
  rintro ⟨rfl,hx⟩
  exact hm hx

include hH hκ hE hnp in
theorem kpSectionCellTest_star {a : T} (ha : StrictMono (fun i => v (a i : F)))
    (x : G) : letI := E.topology
    kpSectionCellTest S E H c ε a (kpTwistedStarMap hn κ H c x) =
      (kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) : ℂ)⁻¹ *
        (kpRegularCell a).indicator (fun _ => (1 : ℂ)) x := by
  let _ := E.topology
  let _ := E.isTopologicalGroup
  let y := kpTwistedStarMap hn κ H c x
  let d := kpSectionCellCoefficient H c a
  have he (z : rootsOfUnity n F) : inl S z * y ∈ kpCoveredRegularCell S E a ↔
      z = d ∧ x ∈ kpRegularCell a :=
    kpSectionCell_translate H c hn hζ κ hH hκ E hE hnp ha x z
  change (((ε d)⁻¹ : ℂˣ) : ℂ) * ((Fintype.card (rootsOfUnity n F) : ℂ) *
    antiGenuineProjection (inl S) ε (kpCoveredRegularCellTest S E a) y) = _
  rw [antiGenuineProjection_apply, mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero),
    Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    change (kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) : ℂ)⁻¹ *
      (kpCoveredRegularCell S E a).indicator (fun _ => (1 : ℂ)) (inl S d * y) = _
    by_cases hx : x ∈ kpRegularCell a
    · rw [Set.indicator_of_mem ((he d).mpr ⟨rfl,hx⟩), Set.indicator_of_mem hx]
    have hnmem : inl S d * y ∉ kpCoveredRegularCell S E a := fun hm => hx ((he d).mp hm).2
    rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hx]
  intro z _ hz
  have h : inl S z * y ∉ kpCoveredRegularCell S E a := fun hm => hz ((he z).mp hm).1
  change _ * ((kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) : ℂ)⁻¹ *
    (kpCoveredRegularCell S E a).indicator (fun _ => (1 : ℂ)) (inl S z * y)) = _
  rw [Set.indicator_of_notMem h, mul_zero, mul_zero]

include hH hκ hE hnp in
/-- The anti-genuine section test matches the elementary test in every tame degree. -/
theorem kpSectionCellMatch {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    letI := E.topology
    KPStarOrbitalMatch hn κ H c (kpRegularCellTest a) (kpSectionCellTest S E H c ε a) := by
  let _ := E.topology
  apply kpHeckeIntegralIdentity_of_pointwise
  intro x _
  rw [kpRegularCellTest_normalized ha, kpSectionCellTest_star H c ε hn hζ κ hH hκ E hE hnp ha]
  by_cases hx : x ∈ kpRegularCell a
  · have hp := (pow_mem_kpRegularCell_iff ha (NeZero.pos n)).mpr hx
    have hs : StrictMono (fun i => v ((a ^ n) i : F)) := by
      intro i j hij
      simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
      exact pow_lt_pow_left₀ (ha hij) zero_le (NeZero.ne n)
    rw [← kpRegularCell_weyl hs hp,
      mul_inv_cancel_left₀ (kpWeylFactor_regular (kpRegularCell_regular hs hp)).1]
  rw [Set.indicator_of_notMem hx, mul_zero, mul_zero]

end Match
end Langlands.KazhdanPatterson
