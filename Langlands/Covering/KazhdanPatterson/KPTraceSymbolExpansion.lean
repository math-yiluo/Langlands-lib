import Langlands.Covering.KazhdanPatterson.KPTraceSymbolPeriod
import Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleHilbertShell
import Langlands.Covering.KazhdanPatterson.KPTameExceptionalRealization
import Langlands.Covering.KazhdanPatterson.KPSphericalCartan

/-! # The center-degree expansion on tame regular cells -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson.KPTracePlace
open HarmonicAnalysis GeneralLinear GeneralLinear.Iwasawa GeneralLinear.BlockShape
open JacquetLanglands CharZeroLocalField BaseChange Hecke.TestFunction _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open scoped Classical ValuativeRel
open private detClass_loc sum_cells from Langlands.Covering.KazhdanPatterson.KPTraceSectionExpansion
open private det_mem_unitGroup_of_mem_integral from Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
attribute [local instance] trivialCoefficientAction
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
local notation "N" => (Fintype.card (rootsOfUnity n p.F) : ℂ)
local notation "D" => kpCenterDegree (r+1) n c
local notation "T" => Fin (r+1) → p.Fˣ
set_option quotPrecheck false in
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup p.F

private theorem level_unit (g : p.Lin) (hg : g ∈ I) : determinant g ∈ FML.unitGroup p.F := by
  have h := (singletons (r+1)).leviCongruenceSubgroup_le_integral p.F hg
  rw [Conductor.principalLevelSubgroup_zero, Conductor.mem_integralSubgroup,
    ← GeneralLinearGroup.mem_integralSubgroup] at h
  exact det_mem_unitGroup_of_mem_integral h

private theorem section_det {b : T} {x : p.E} (hx : kpSectionCellTest p.G p.D p.H c p.ε.val b x ≠ 0) :
    ∃ t : p.Fˣ, ∃ v ∈ FML.unitGroup p.F, determinant (projection p.G x) = t ^ n * v := by
  change (((p.ε.val (kpSectionCellCoefficient p.H c b))⁻¹ : ℂˣ) : ℂ) *
    (N * kpTraceProjectedFactor (inl p.G) p.ε.val (kpCoveredRegularCellTest p.G p.D b) x) ≠ 0 at hx
  obtain ⟨z,hz⟩ := kpTraceProjectedFactor_support _ _ _ _ (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).2).2
  have hz' : inl p.G z * x ∈ kpCoveredRegularCell p.G p.D b := by
    by_contra he
    apply hz
    change (kpWeylDiscriminantFactor (diagonalUnits (b ^ n)) : ℂ)⁻¹ *
      (kpCoveredRegularCell p.G p.D b).indicator (fun _ => (1 : ℂ)) (inl p.G z * x) = 0
    rw [Set.indicator_of_notMem he, mul_zero]
  have hm := kpCoveredRegularCell_projection p.G p.D hz'
  rw [map_mul, projection_inl, one_mul, kpRegularCell, mem_doubleCosetSet] at hm
  obtain ⟨l, hl, k, hk, he⟩ := hm
  refine ⟨determinant (diagonalUnits b), _, mul_mem (p.level_unit l hl) (p.level_unit k hk), ?_⟩
  rw [he, map_mul, map_mul, map_pow, map_pow]
  ac_rfl

variable {u : p.Fˣ}

private theorem symbol_unit (hnp : n.Coprime (residueChar p.F))
    (hu : IsUniformizingElement (ValuativeRel.valuation p.F) u)
    {v : p.Fˣ} (hv : v ∈ FML.unitGroup p.F) (h : p.H u v = 1) : ∃ t, t ^ n = v := by
  have hres : (n : 𝓀[p.F]) ≠ 0 := fun h0 =>
    (residueChar_prime p.F).coprime_iff_not_dvd.mp hnp.symm
      ((CharP.cast_eq_zero_iff 𝓀[p.F] (ringChar 𝓀[p.F]) n).mp h0)
  apply (hilbert_forall_eq_one_iff_exists_pow p.hζ (fun z => Subtype.ext z.property) p.hH v).mp
  intro a
  obtain ⟨j, k, hk, rfl⟩ := exists_zpow_mul_unit hu a
  have h1 := (hilbert_forall_unitGroup_eq_one_iff p.hζ p.hH hres v
    (FML.ord_unitGroup p.F v hv)).mpr (dvd_zero _) k ((mem_unitGroup_iff_valuation k).mpr hk)
  rw [map_mul, h1, map_zpow, hilbertParameter_skew p.hζ p.hH u v, h, inv_one, one_zpow, mul_one]

private theorem symbol_detects (hnp : n.Coprime (residueChar p.F))
    (hu : IsUniformizingElement (ValuativeRel.valuation p.F) u)
    {b : T} {x : p.E} (hx : kpSectionCellTest p.G p.D p.H c p.ε.val b x ≠ 0) :
    (p.symbolClass u (p.detClass x) : ℂ) = 1 ↔ x ∈ determinantPowerPreimage p.G n := by
  refine ⟨fun h => ?_,fun h => by rw [(p.detClass_eq_one x).mpr h, map_one, Units.val_one]⟩
  change (p.ε.val (p.H u (determinant (projection p.G x))) : ℂ) = 1 at h
  have h1 := (map_eq_one_iff p.ε.val p.ε.property).mp (Units.ext h)
  obtain ⟨t,v,hv,he⟩ := p.section_det hx
  rw [he, map_mul, map_pow, show p.H u t ^ n = 1 from Subtype.ext (p.H u t).property, one_mul] at h1
  obtain ⟨s,rfl⟩ := p.symbol_unit hnp hu hv h1
  exact ⟨t*s,(mul_pow t s n).trans he.symm⟩

private theorem cyclic_cut (hnp : n.Coprime (residueChar p.F))
    (hu : IsUniformizingElement (ValuativeRel.valuation p.F) u) (b : T) :
    let f := kpSectionCellTest p.G p.D p.H c p.ε.val b
    p.powerCut f = N⁻¹ • ((n : ℂ)⁻¹ • ∑ j ∈ Finset.range n,
      Character.weightedTest ((p.symbolClass u ^ j).comp p.detClass)
        (detClass_loc p _) f) := by
  intro f
  ext x
  rw [powerCut_apply]
  simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Character.weightedTest_apply, MonoidHom.comp_apply, MonoidHom.pow_apply,
    Units.val_pow_eq_pow_val, ← Finset.sum_mul]
  by_cases hx : f x = 0
  · rw [Set.indicator_apply]
    simp [hx]
  have hd := p.symbol_detects hnp hu hx
  by_cases h : x ∈ determinantPowerPreimage p.G n
  · rw [Set.indicator_of_mem h, hd.mpr h]
    simp [inv_mul_cancel_left₀ (show (n : ℂ) ≠ 0 by exact_mod_cast NeZero.ne n)]
  have he : (p.symbolClass u (p.detClass x) : ℂ) ^ n = 1 := by
    let z := p.H u (determinant (projection p.G x))
    change (p.ε.val z : ℂ) ^ n = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show z ^ n = 1 from Subtype.ext z.property,
      map_one, Units.val_one]
  rw [Set.indicator_of_notMem h, geom_sum_eq (mt hd.mp h), he]
  simp

theorem cover_symbolTrace (hnp : n.Coprime (residueChar p.F))
    (hu : IsUniformizingElement (ValuativeRel.valuation p.F) u) (b : T) (a : p.Term) :
    p.cover a (p.sectionPair b) = N⁻¹ * ((D : ℂ)⁻¹ * ∑ j ∈ Finset.range D,
      p.symbolTrace u a (kpSectionCellTest p.G p.D p.H c p.ε.val b) j) := by
  rw [← (p.symbolPeriod u a _).2, cover, sectionPair, p.cyclic_cut hnp hu b, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, map_sum]
  refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_))
  exact (Character.distribution_twist_weightedTest p.ν _ a.ha _ (detClass_loc p _) _ _).symm

/-- The twists in one period, counted with their Jacquet multiplicities. -/
def symbolExponents (hD : IsKPNormalizedIntegralSplitData p.G p.D p.hn)
    (hnp : n.Coprime (residueChar p.F)) (hu : IsUniformizingElement (ValuativeRel.valuation p.F) u)
    (a : p.Term) : Multiset (Fin (r+1) → ℂˣ) :=
  ∑ j : Fin D, kpSectionCellExponents p.G p.D p.H c p.diagonal p.hn
    (kpCellLevel_le_base p.G p.D hD) hnp hu.1
    (twist ((p.symbolClass u ^ j.val).comp p.detClass) a.L.obj.representation)
    (p.detClass_admissible a _)

def SymbolExpansionStatement : Prop :=
  ∀ (hD : IsKPNormalizedIntegralSplitData p.G p.D p.hn) (hnp : n.Coprime (residueChar p.F)),
    LocalField.residueNormalizedAbsoluteValue p.F (n : p.F) = 1 →
    ∀ {v : p.Fˣ} (hv : IsUniformizingElement (ValuativeRel.valuation p.F) v) (w : StrictWeight (r+1)),
    p.factor * p.sectionVolume ≠ 0 ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ p.Lin V) (hπ : IsAdmissible π),
      p.factor * Character.distribution p.μ π hπ (p.sectionPair (uniformizerDiagonal v w.val)).1 =
        p.factor * p.sectionVolume * kpCellCharacterSum (kpCellExponents hv.1 π hπ) w) ∧
    ∀ a : p.Term, p.cover a (p.sectionPair (uniformizerDiagonal v w.val)) =
      p.factor * p.sectionVolume * kpCellCharacterSum (p.symbolExponents hD hnp hv a) w

theorem symbolExpansion : p.SymbolExpansionStatement := by
  intro hD hnp hn1 v hv w
  have hf : p.factor = (D : ℂ)⁻¹ := by
    rw [factor, hn1, kpCharacterLiftConstant_of_tame c hn1, Complex.ofReal_one, one_pow,
      one_mul, Complex.ofReal_natCast]
  refine ⟨mul_ne_zero ?_ p.sectionVolume_ne_zero, ?_, ?_⟩
  · rw [hf]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr
      (Nat.pos_of_dvd_of_pos (kpCenterDegree_dvd (r+1) n c) (NeZero.pos n)).ne')
  · intro V _ _ π hπ
    rw [(p.sectionExpansion hD hnp hv.1 w).2.1 V π hπ, mul_assoc]
  intro a
  rw [cover_symbolTrace p hnp hv, ← Fin.sum_univ_eq_sum_range, symbolExponents, sum_cells,
    hf, p.sectionVolume_eq hD]
  have he (j : Fin D) := kpSectionCell_expansion p.G p.D p.H c p.diagonal p.hn
    (kpCellLevel_le_base p.G p.D hD) hnp hv.1 p.ε.val _ (p.detClass_genuine a (p.symbolClass v ^ j.val))
    w p.ν (p.detClass_admissible a _)
  simp_rw [symbolTrace, he]
  rw [← Finset.mul_sum, mul_left_comm N⁻¹, ← mul_assoc N⁻¹, ← mul_assoc N⁻¹,
    inv_mul_cancel₀ (show N ≠ 0 by exact_mod_cast Fintype.card_ne_zero), one_mul, ← mul_assoc]
  rfl

end Langlands.KazhdanPatterson.KPTracePlace
