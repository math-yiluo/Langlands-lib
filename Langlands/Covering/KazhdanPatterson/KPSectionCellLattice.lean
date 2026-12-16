import Langlands.Covering.KazhdanPatterson.KPSectionCellMatch
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter

/-! # Jacquet exponents of the section-normalized elementary tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Jacquet CharZeroLocalField Hecke.TestFunction HarmonicAnalysis MeasureTheory
open Multiplicative
open NormalizedTwoCocycle.Extension (projection inl)
open scoped NNReal
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "B" => singletons (r + 1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "T" => Fin (r + 1) → Fˣ

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hσ : ∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

set_option quotPrecheck false in
local notation "P" => kpTorusPowerSection σ H c n (fun z => Subtype.ext z.property) hσ

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The raw power and the diagonal section differ on Jacquet invariants by the same
scalar as on the original representation. -/
theorem kpSectionCell_action (π : Representation ℂ σ.Extension V)
    (ε : rootsOfUnity n F →* ℂˣ) (hε : ∀ z x, π (inl σ z) x = (ε z : ℂ) • x)
    {U : Subgroup σ.Extension} (hM : leviPreimage B σ ≤ Subgroup.normalizer U)
    (K : Subgroup σ.Extension) (a : T) :
    elementaryJacquetAction π U (leviPreimage B σ) hM K (kpCoveredCellDiagonal σ a) =
      (ε (kpSectionCellCoefficient H c a) : ℂ) •
        elementaryJacquetAction π U (leviPreimage B σ) hM K (P a) := by
  ext x
  change action π U (leviPreimage B σ) hM (kpCoveredCellDiagonal σ a).val x.val =
    (ε (kpSectionCellCoefficient H c a) : ℂ) • action π U (leviPreimage B σ) hM (P a).val x.val
  obtain ⟨y,hy⟩ := Jacquet.mk_surjective π U x.val
  rw [← hy, action_mk, action_mk]
  change Jacquet.mk π U (π (kpNthPowerLift σ n (diagonalUnits a)) y) =
    _ • Jacquet.mk π U (π (NormalizedTwoCocycle.Extension.sectionMap σ (diagonalUnits (a ^ n))) y)
  rw [← kpSectionCellCoefficient_mul σ H c hσ, map_mul, Module.End.mul_apply, hε, map_smul]

variable {ϖ : Fˣ}

private def sectionSlope (r : ℕ) : StrictWeight (r+1) :=
  ⟨fun i => -(i.val : ℤ), fun _ _ h => neg_lt_neg (Int.ofNat_lt.mpr (Fin.lt_def.mp h))⟩

/-- Eigencharacters counted with multiplicities for the normalized action of the
power section on the fixed vectors of the Borel Jacquet module. -/
def kpSectionCellExponents (hn : (n : F) ≠ 0)
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) (hnp : n.Coprime (residueChar F))
    (hϖ : v (ϖ : F) < 1) (π : Representation ℂ σ.Extension V) :
    letI := D.topology
    ∀ (_ : IsAdmissible π), Multiset (Fin (r + 1) → ℂˣ) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro hπ
  have hf := finiteDimensional_fixedVectors_action_of_iwahoriContraction π hπ.1
    (D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F))
    (kpCoveredRegularCell_contraction σ D hn hD hnp (kpCell_strict hϖ (sectionSlope r)))
    (kpParabolicTriple σ D hn B).normalizes (hπ.2 (D.liftOpenSubgroup I))
  refine @kpLatticeExponents _ _ _ _ (kpCellLattice π (kpParabolicTriple σ D hn B).normalizes
    (D.liftSubgroup I) P n ϖ) ?_
  exact hf

private theorem section_cancel (z : ℂˣ) (a b c t : ℂ) :
    ((z⁻¹ : ℂˣ) : ℂ) * (a * (b * c * ((z : ℂ) * t))) = a * b * (c * t) := by
  rw [show a * (b * c * ((z : ℂ) * t)) = (z : ℂ) * (a * b * (c * t)) by ring,
    ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

set_option maxHeartbeats 1500000 in
theorem kpSectionCell_expansion [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) (hnp : n.Coprime (residueChar F))
    (hϖ : v (ϖ : F) < 1) (ε : rootsOfUnity n F →* ℂˣ) (π : Representation ℂ σ.Extension V)
    (hε : ∀ z x, π (inl σ z) x = (ε z : ℂ) • x) (w : StrictWeight (r+1)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hπ : IsAdmissible π),
    Character.distribution μ π hπ (kpSectionCellTest σ D H c ε (uniformizerDiagonal ϖ w.val)) =
      (Fintype.card (rootsOfUnity n F) : ℂ) * (μ.real (D.liftSubgroup I : Set σ.Extension) : ℂ) *
        ((kpSectionCellExponents σ D H c hσ hn hD hnp hϖ π hπ).map
          (fun z => tupleWeightCharacter z (ofAdd w.val))).sum := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hπ
  have hs := kpCell_strict hϖ w
  have hp : StrictMono (fun i => v (((uniformizerDiagonal ϖ w.val) ^ n) i : F)) := by
    intro i j hij
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_pow_left₀ (hs hij) zero_le (by exact fun e => hn (by rw [e, Nat.cast_zero]))
  rw [kpSectionCellTest, map_smul, smul_eq_mul,
    kpProjectedRegularCell_trace σ D hn hD hnp ε π hε hs μ hπ]
  erw [kpSectionCell_action σ H c hσ π ε hε, map_smul, smul_eq_mul]
  dsimp only [kpSectionCellExponents]
  erw [← trace_eq_kpLatticeExponents, kpCellLattice_trace]
  erw [kpNormalizedCellTrace_eq hp]
  exact section_cancel _ _ _ _ _

end Langlands.KazhdanPatterson
