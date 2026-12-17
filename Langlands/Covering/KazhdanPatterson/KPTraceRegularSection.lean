import Langlands.BaseChange.EllipticTransfer
import Langlands.Covering.KazhdanPatterson.KPTracePlace
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteProjection
import Langlands.Covering.KazhdanPatterson.KPSectionCellMatch
import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist

/-! # Centrally matched regular cells in tame degree -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson.KPTracePlace
open GeneralLinear GeneralLinear.Iwasawa JacquetLanglands CharZeroLocalField
open BaseChange HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
local notation "T" => Fin (r+1) → p.Fˣ
local notation "v" => ValuativeRel.valuation p.F
local notation "N" => (Fintype.card (rootsOfUnity n p.F) : ℂ)
local notation "P" => (determinantPowerPreimage p.G n : Set p.E)

/-- Restrict to the determinant-power subgroup and convert a coefficient
average to the normalization for the coefficient sum in `kpStarPullback`. -/
def powerCut (f : SchwartzBruhat p.E) : SchwartzBruhat p.E :=
  let h : IsClopen P := (determinantPowerPreimageOpenSubgroup n p.G p.hn p.D).isClopen
  N⁻¹ • cutOff f h.isOpen h.isClosed.isOpen_compl disjoint_compl_right (by simp)

theorem powerCut_apply (f : SchwartzBruhat p.E) (y : p.E) :
    p.powerCut f y = N⁻¹ * (P).indicator f y := by
  rfl

theorem powerCut_sum (f : SchwartzBruhat p.E) (hf : IsAntiGenuine (inl p.G) p.ε.val f)
    (x : p.Lin) :
    (∑ z, p.powerCut f (inl p.G z * kpTwistedStarMap p.hn p.K p.H c x) * (p.ε.val z : ℂ)) =
      f (kpTwistedStarMap p.hn p.K p.H c x) := by
  let y := kpTwistedStarMap p.hn p.K p.H c x
  have term (z : rootsOfUnity n p.F) :
      p.powerCut f (inl p.G z * y) * (p.ε.val z : ℂ) = N⁻¹ * f y := by
    have hz : inl p.G z * y ∈ P := by
      change projection p.G _ ∈ determinantPowerSubgroup n (r+1) p.F
      rw [map_mul, projection_inl, one_mul, projection_kpTwistedStarMap,
        mem_determinantPowerSubgroup, map_pow]
      exact ⟨_,rfl⟩
    rw [powerCut_apply, Set.indicator_of_mem hz, hf, Units.val_inv_eq_inv_val,
      mul_assoc, mul_comm _ (p.ε.val z : ℂ), mul_inv_cancel_left₀ (p.ε.val z).ne_zero]
  rw [Finset.sum_congr rfl (fun z _ => term z), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

/-- The regular test used with the local central measures of a trace place. -/
def sectionPair (a : T) : p.Test :=
  (kpRegularCellTest a, p.powerCut (kpSectionCellTest p.G p.D p.H c p.ε.val a))

private theorem strict_power {a : T} (ha : StrictMono (fun i => v (a i : p.F))) :
    StrictMono (fun i => v ((a ^ n) i : p.F)) := by
  intro i j hij
  simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
  exact pow_lt_pow_left₀ (ha hij) zero_le (NeZero.ne n)

theorem sectionPair_linear {a : T} (ha : StrictMono (fun i => v (a i : p.F)))
    (x : p.Lin) (hx : (p.sectionPair a).1 x ≠ 0) : IsRegularSemisimple (x ^ n) := by
  apply kpRegularCell_regular (p.strict_power ha)
  apply (pow_mem_kpRegularCell_iff ha (NeZero.pos n)).mpr
  by_contra h
  apply hx
  change (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ)⁻¹ *
    (kpRegularCell a).indicator (fun _ => (1 : ℂ)) x = 0
  rw [Set.indicator_of_notMem h, mul_zero]

theorem sectionPair_cover {a : T} (ha : StrictMono (fun i => v (a i : p.F)))
    (y : p.E) (hy : (p.sectionPair a).2 y ≠ 0) : y ∈ P ∧ IsRegularSemisimple (projection p.G y) := by
  change p.powerCut (kpSectionCellTest p.G p.D p.H c p.ε.val a) y ≠ 0 at hy
  rw [powerCut_apply] at hy
  have h := (mul_ne_zero_iff.mp hy).2
  have hp : y ∈ P := by_contra fun e => h (Set.indicator_of_notMem e _)
  rw [Set.indicator_of_mem hp] at h
  change (((p.ε.val (kpSectionCellCoefficient p.H c a))⁻¹ : ℂˣ) : ℂ) *
    (N * kpTraceProjectedFactor (inl p.G) p.ε.val (kpCoveredRegularCellTest p.G p.D a) y) ≠ 0 at h
  obtain ⟨z,hz⟩ := kpTraceProjectedFactor_support _ _ _ _ (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).2
  have hz' : inl p.G z * y ∈ kpCoveredRegularCell p.G p.D a := by
    by_contra he
    apply hz
    change (kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) : ℂ)⁻¹ *
      (kpCoveredRegularCell p.G p.D a).indicator (fun _ => (1 : ℂ)) (inl p.G z * y) = 0
    rw [Set.indicator_of_notMem he, mul_zero]
  have hm := kpCoveredRegularCell_projection p.G p.D hz'
  rw [map_mul, projection_inl, one_mul] at hm
  exact ⟨hp,kpRegularCell_regular (p.strict_power ha) hm⟩

private theorem diagonal_zero (a b : T) :
    p.K (diagonalUnits a, diagonalUnits b) = torusPairing p.H 0 a b := by
  have hskew (x y : p.Fˣ) : p.H⁻¹ x y * p.H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew p.hζ p.hH x y, inv_inv, inv_mul_cancel]
  exact steinbergKPCocycle_diagonal p.hc p.ψ n p.hn (fun z => Subtype.ext z.property) p.H 0
    (fun _ => p.hψ _) hskew a b

theorem sectionPair_pullback (hD : IsKPNormalizedIntegralSplitData p.G p.D p.hn)
    (hnp : n.Coprime (residueChar p.F)) {a : T} (ha : StrictMono (fun i => v (a i : p.F)))
    (x : p.Lin) : (p.sectionPair a).1 x = kpStarPullback p.hn p.K p.H c p.ε (p.sectionPair a).2 x := by
  unfold sectionPair kpStarPullback
  dsimp only
  rw [powerCut_sum _ _ (kpSectionCellTest_anti p.G p.D p.H c p.ε.val a),
    kpSectionCellTest_star p.H c p.ε.val p.hn p.hζ p.K p.hH p.diagonal_zero p.D hD hnp ha]
  by_cases hx : x ∈ kpRegularCell a
  · have hx' := (pow_mem_kpRegularCell_iff ha (NeZero.pos n)).mpr hx
    have h₁ := (kpWeylFactor_regular (kpRegularCell_regular ha hx)).1
    have h₂ := (kpWeylFactor_regular (kpRegularCell_regular (p.strict_power ha) hx')).1
    rw [← kpRegularCell_weyl (p.strict_power ha) hx', mul_inv_cancel_left₀ h₂,
      ← kpRegularCellTest_normalized ha x, mul_div_cancel_left₀ _ h₁]
  change (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ)⁻¹ *
    (kpRegularCell a).indicator (fun _ => (1 : ℂ)) x = _
  rw [Set.indicator_of_notMem hx, mul_zero, mul_zero, mul_zero, zero_div]

/-- Matching with the prescribed central measures and both regularity
conditions for every strict diagonal, including even tame degree. -/
def RegularSectionStatement : Prop :=
  IsKPNormalizedIntegralSplitData p.G p.D p.hn → n.Coprime (residueChar p.F) →
  ∀ a : T, StrictMono (fun i => v (a i : p.F)) →
    p.Matches (p.sectionPair a) ∧
    (∀ x, (p.sectionPair a).1 x ≠ 0 → IsRegularSemisimple (x ^ n)) ∧
    (∀ y, (p.sectionPair a).2 y ≠ 0 → y ∈ P ∧ IsRegularSemisimple (projection p.G y))

theorem regularSection : p.RegularSectionStatement := by
  intro hD hnp a ha
  refine ⟨?_,p.sectionPair_linear ha,p.sectionPair_cover ha⟩
  exact p.matches_star ⟨p.sectionPair a,p.sectionPair_cover ha,p.sectionPair_pullback hD hnp ha⟩

end Langlands.KazhdanPatterson.KPTracePlace
