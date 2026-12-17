import Langlands.Covering.KazhdanPatterson.KPTraceRegularSection
import Langlands.Covering.KazhdanPatterson.KPAffineIntegralPair
import Langlands.Covering.KazhdanPatterson.KPSectionCellLattice
import Langlands.Covering.KazhdanPatterson.KPCellExponentMatch
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Clifford.RestrictionHomCount

/-! # Determinant Fourier expansion of the regular trace pair -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson.KPTracePlace
open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands CharZeroLocalField
open BaseChange HarmonicAnalysis _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
local notation "N" => (Fintype.card (rootsOfUnity n p.F) : ℂ)
set_option quotPrecheck false in
local notation "I" => (singletons (r+1)).leviCongruenceOpenSubgroup p.F

abbrev PowerClasses := p.Fˣ ⧸ (powMonoidHom (α := p.Fˣ) n).range
abbrev PowerDual := p.PowerClasses →* ℂˣ

scoped instance : Fintype p.PowerClasses := by
  letI := GaloisCohomology.Local.finiteIndex_range_powMonoidHom p.hn
  exact Fintype.ofFinite _

scoped instance : Fintype p.PowerDual := by
  letI : Finite p.PowerDual := Clifford.finite_characters (A := p.PowerClasses)
  exact Fintype.ofFinite _

/-- Determinant of the projection modulo powers. -/
def detClass : p.E →* p.PowerClasses :=
  (QuotientGroup.mk' _).comp (determinant.comp (projection p.G))

theorem detClass_eq_one (y : p.E) :
    p.detClass y = 1 ↔ y ∈ determinantPowerPreimage p.G n :=
  QuotientGroup.eq_one_iff _

theorem detClass_open (χ : p.PowerDual) :
    IsOpen ((χ.comp p.detClass).ker : Set p.E) := by
  apply Subgroup.isOpen_mono (H₁ := determinantPowerPreimage p.G n) _
    (determinantPowerPreimageOpenSubgroup n p.G p.hn p.D).isOpen
  intro y hy
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, (p.detClass_eq_one y).mpr hy, map_one]

theorem detClass_admissible (a : p.Term) (χ : p.PowerDual) :
    IsAdmissible (twist (χ.comp p.detClass) a.L.obj.representation) :=
  (isAdmissible_twist_iff _ _ (p.detClass_open χ)).mpr a.ha

theorem detClass_genuine (a : p.Term) (χ : p.PowerDual) (z : rootsOfUnity n p.F) (x : a.L.obj) :
    twist (χ.comp p.detClass) a.L.obj.representation (inl p.G z) x = (p.ε.val z : ℂ) • x := by
  change (χ (p.detClass (inl p.G z)) : ℂ) • a.L.obj.representation (inl p.G z) x = _
  rw [detClass, MonoidHom.comp_apply, MonoidHom.comp_apply, projection_inl, map_one,
    map_one, map_one, Units.val_one, one_smul]
  exact a.L.property z x

private theorem detClass_loc (χ : p.PowerDual) :
    IsLocallyConstant fun y => ((χ.comp p.detClass) y : ℂ) :=
  (isLocallyConstant_of_isOpen_character_ker _ (p.detClass_open χ)).comp Units.val

local notation "q" => (Fintype.card p.PowerClasses : ℂ)

private theorem powerCut_fourier (f : SchwartzBruhat p.E) :
    p.powerCut f = (N⁻¹ * q⁻¹) • ∑ χ : p.PowerDual,
      Character.weightedTest (χ.comp p.detClass) (p.detClass_loc χ) f := by
  ext y
  rw [powerCut_apply]
  simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Character.weightedTest_apply, MonoidHom.comp_apply, ← Finset.sum_mul]
  rw [Clifford.sum_characters_apply (A := p.PowerClasses) (p.detClass y)]
  by_cases h : y ∈ determinantPowerPreimage p.G n
  · rw [ite_eq_left ((p.detClass_eq_one y).mpr h), Set.indicator_of_mem h, mul_assoc,
      inv_mul_cancel_left₀ (show q ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]
  rw [ite_eq_right (mt (p.detClass_eq_one y).mp h), Set.indicator_of_notMem h, zero_mul, mul_zero,
    mul_zero]

theorem powerCut_distribution (a : p.Term) (f : SchwartzBruhat p.E) :
    Character.distribution p.ν a.L.obj.representation a.ha (p.powerCut f) =
      (N⁻¹ * q⁻¹) * ∑ χ : p.PowerDual, Character.distribution p.ν
        (twist (χ.comp p.detClass) a.L.obj.representation) (p.detClass_admissible a χ) f := by
  rw [powerCut_fourier, map_smul, smul_eq_mul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun χ _ =>
    (Character.distribution_twist_weightedTest p.ν _ a.ha _ (p.detClass_loc χ) _ f).symm

/-- The common volume of the ordinary level and its chosen lift. -/
def sectionVolume : ℂ := (p.μ.real (I : Set p.Lin) : ℂ)

theorem sectionVolume_eq (hD : IsKPNormalizedIntegralSplitData p.G p.D p.hn) :
    p.sectionVolume = (p.ν.real (p.D.liftSubgroup I : Set p.E) : ℂ) := by
  have he : projection p.G '' (p.D.liftSubgroup I : Set p.E) = (I : Set p.Lin) := by
    ext g
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact p.D.projection_mem_of_mem_liftSubgroup I hx,
      p.D.exists_projection_eq_of_mem I (kpCellLevel_le_base p.G p.D hD)⟩
  have hv := kpSheetVolume p.D.isOpenMap_projection (kpLocalSheetMeasure p.D p.ν).choose_spec.2
    (p.D.isOpen_liftSubgroup I) (p.D.isCompact_liftSubgroup I
      ((singletons (r+1)).isCompact_leviCongruenceOpenSubgroup p.F))
    (p.D.injOn_projection_liftSubgroup I)
  rw [he] at hv
  rw [sectionVolume, measureReal_def, hv, measureReal_def]

theorem sectionVolume_ne_zero : p.sectionVolume ≠ 0 := by
  have h := (singletons (r+1)).isCompact_leviCongruenceOpenSubgroup p.F
  have hp := (I).isOpen.measure_pos p.μ (Set.nonempty_of_mem (I).one_mem)
  rw [sectionVolume, measureReal_def]
  exact_mod_cast (ENNReal.toReal_pos hp.ne' h.measure_lt_top.ne).ne'

private theorem sum_cells {A : Type} [Fintype A] (m : A → Multiset (Fin (r+1) → ℂˣ))
    (w : StrictWeight (r+1)) :
    kpCellCharacterSum (∑ i, m i) w = ∑ i, kpCellCharacterSum (m i) w := by
  let E : Multiset (Fin (r+1) → ℂˣ) →+ ℂ := {
    toFun := fun b => kpCellCharacterSum b w
    map_zero' := by simp [kpCellCharacterSum]
    map_add' := fun b d => by rw [kpCellCharacterSum, Multiset.map_add, Multiset.sum_add]; rfl }
  exact map_sum E _ _

variable {ϖ : p.Fˣ}

/-- Each summand retains its own Jacquet multiplicities, including those from
isomorphic twists. -/
def sectionExponents (hD : IsKPNormalizedIntegralSplitData p.G p.D p.hn)
    (hnp : n.Coprime (residueChar p.F)) (hϖ : ValuativeRel.valuation p.F (ϖ : p.F) < 1)
    (a : p.Term) : Multiset (Fin (r+1) → ℂˣ) :=
  ∑ χ : p.PowerDual, kpSectionCellExponents p.G p.D p.H c p.diagonal p.hn
    (kpCellLevel_le_base p.G p.D hD) hnp hϖ (twist (χ.comp p.detClass) a.L.obj.representation)
    (p.detClass_admissible a χ)

def SectionExpansionStatement : Prop :=
  ∀ (hD : IsKPNormalizedIntegralSplitData p.G p.D p.hn) (hnp : n.Coprime (residueChar p.F))
    {u : p.Fˣ} (hu : ValuativeRel.valuation p.F (u : p.F) < 1) (w : StrictWeight (r+1)),
    p.sectionVolume ≠ 0 ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ p.Lin V) (hπ : IsAdmissible π),
      Character.distribution p.μ π hπ (p.sectionPair (uniformizerDiagonal u w.val)).1 =
        p.sectionVolume * kpCellCharacterSum (kpCellExponents hu π hπ) w) ∧
    ∀ a : p.Term, p.cover a (p.sectionPair (uniformizerDiagonal u w.val)) =
      q⁻¹ * p.sectionVolume * kpCellCharacterSum (p.sectionExponents hD hnp hu a) w

theorem sectionExpansion : p.SectionExpansionStatement := by
  intro hD hnp u hu w
  refine ⟨p.sectionVolume_ne_zero, fun V _ _ π hπ => kpRegularCell_expansion p.μ hu π hπ w, ?_⟩
  intro a
  rw [cover, sectionPair, powerCut_distribution, sectionExponents, sum_cells, sectionVolume_eq p hD]
  have he (χ : p.PowerDual) := kpSectionCell_expansion p.G p.D p.H c p.diagonal p.hn
    (kpCellLevel_le_base p.G p.D hD) hnp hu p.ε.val _ (p.detClass_genuine a χ) w p.ν
    (p.detClass_admissible a χ)
  simp_rw [he]
  rw [← Finset.mul_sum, ← mul_assoc, mul_assoc N⁻¹, mul_comm q⁻¹, ← mul_assoc N⁻¹,
    ← mul_assoc N⁻¹, inv_mul_cancel₀ (show N ≠ 0 by exact_mod_cast Fintype.card_ne_zero),
    one_mul, mul_comm _ q⁻¹]
  rfl

end Langlands.KazhdanPatterson.KPTracePlace
