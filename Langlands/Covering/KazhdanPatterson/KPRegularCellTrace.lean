import Langlands.Covering.KazhdanPatterson.KPRegularCellContraction
import Langlands.Covering.KazhdanPatterson.KPChamberDiscriminant
import Langlands.Representation.Aubert.GeneralLinearLocalFieldModulusProof
import Langlands.Representation.Jacquet.IwahoriModulusIndex
import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement

/-! # Exact mass and Jacquet traces for regular elementary tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands
open BaseChange Jacquet CharZeroLocalField Hecke.TestFunction HarmonicAnalysis MeasureTheory
open NormalizedTwoCocycle.Extension (projection inl)
open scoped NNReal
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "B" => singletons (r + 1)
set_option quotPrecheck false in
local notation "I" => (B).leviCongruenceOpenSubgroup F
local notation "T" => Fin (r + 1) → Fˣ
set_option quotPrecheck false in
local notation "N" => (B).unipotentSubgroup F
set_option quotPrecheck false in
local notation "δ" => (LocalFieldData.ofInstances F).leviModulus B

private theorem coord (i : Fin (r + 1)) : (B).coordinateBlock i = i := by
  have h := (B).coordinateBlock_index_eq i (0 : Fin 1)
  rwa [singletons_index] at h

/-- On a strict cell the inverse modulus is the square of the Weyl factor. -/
theorem kpCellDiagonal_weyl_sq {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    kpWeylDiscriminantFactor (diagonalUnits a) ^ 2 =
      (((δ (singletonLevi F a) : ℝ≥0) : ℝ))⁻¹ := by
  have h := weylDiscriminant_eq_block_prod_inv_modulus B (RingHom.id F) (fun _ _ => Iff.rfl)
    (singletonLevi F a) 1 a (by
      rw [map_one, inv_one, one_mul, mul_one, leviEmbedding_singletonLevi_eq_diagonalUnits]
      simp) (fun i j hij => ha (by simpa only [coord] using hij))
  have hd (i : Fin (B).length) : weylDiscriminant (singletonLevi F a i) = 1 := by
    have he : singletonLevi F a i = diagonalUnits (fun _ : Fin 1 => a i) := by
      apply Units.ext
      rw [diagonalUnits_val]
      rfl
    rw [he, weylDiscriminant_diagonalUnits]
    simp
  simp only [hd, map_one, Finset.prod_const_one, one_mul, leviEmbedding_singletonLevi_eq_diagonalUnits] at h
  rw [kpWeylDiscriminantFactor, Real.sq_sqrt (AbsoluteValue.nonneg _ _)]
  exact congrArg (fun x : ℝ≥0 => (x : ℝ)) h

theorem kpCellDiagonal_weyl {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    kpWeylDiscriminantFactor (diagonalUnits a) = (kpDiagonalHalfModulus F a)⁻¹ := by
  rw [kpDiagonalHalfModulus_eq_sqrt_leviModulus, Real.coe_sqrt, ← Real.sqrt_inv,
    ← kpCellDiagonal_weyl_sq ha, kpWeylDiscriminantFactor, Real.sqrt_sq (Real.sqrt_nonneg _)]

private theorem index_of_modulus {a : T} (ha : StrictMono (fun i => v (a i : F)))
    {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
    {K : OpenSubgroup L} (hK : IsCompact (K : Set L))
    {U M W : Subgroup L} (hU : IsClosed (U : Set L)) (hM : M ≤ Subgroup.normalizer U)
    {g : L} (hg : IsIwahoriContraction K U M W g)
    (he : HaarModulus.closedNormalizerCharacter U hU ⟨g, hM hg.mem_levi⟩ = δ (singletonLevi F a)) :
    (Nat.card (K ⧸ conjIntersectionSubgroup K g) : ℝ) =
      kpWeylDiscriminantFactor (diagonalUnits a) ^ 2 := by
  have h := closedNormalizerCharacter_mul_iwahoriIndex hK hU (hM hg.mem_levi) hg.upper
  rw [he] at h
  have hh := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one] at hh
  rw [natCard_quotient_conjIntersectionSubgroup hg hM, kpCellDiagonal_weyl_sq ha]
  exact eq_inv_of_mul_eq_one_right hh

theorem kpRegularCell_index {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    (Nat.card (I ⧸ conjIntersectionSubgroup I (diagonalUnits a)) : ℝ) =
      kpWeylDiscriminantFactor (diagonalUnits a) ^ 2 := by
  apply index_of_modulus ha ((B).isCompact_leviCongruenceOpenSubgroup F)
    ((B).isClosed_unipotentSubgroup F) ((B).leviSubgroup_le_normalizer_unipotentSubgroup F)
    (kpRegularCell_contraction ha)
  have h := DFunLike.congr_fun (Parabolic.localFieldGeneralLinearModulusCompatibility F
    (LocalFieldData.ofInstances F) (r + 1) B) ((B).leviInParabolic F (singletonLevi F a))
  rw [MonoidHom.comp_apply, leviProjection_section] at h
  rw [← h]
  apply congrArg (HaarModulus.closedNormalizerCharacter N ((B).isClosed_unipotentSubgroup F))
  exact Subtype.ext (leviEmbedding_singletonLevi_eq_diagonalUnits a).symm

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

set_option maxHeartbeats 1000000 in
theorem kpCoveredRegularCell_index (hn : (n : F) ≠ 0)
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) (hnp : n.Coprime (residueChar F))
    {a : T} (ha : StrictMono (fun i => v (a i : F))) : letI := D.topology
    (Nat.card (D.liftOpenSubgroup I ⧸ conjIntersectionSubgroup (D.liftOpenSubgroup I)
      (kpNthPowerLift σ n (diagonalUnits a))) : ℝ) =
      kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) ^ 2 := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.locallyCompactSpace
  let P := kpParabolicTriple σ D hn B
  have hs : StrictMono (fun i => v ((a ^ n) i : F)) := by
    intro i j hij
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_pow_left₀ (ha hij) zero_le (fun e => hn (by rw [e, Nat.cast_zero]))
  refine index_of_modulus hs (D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F))
    P.closed_U P.normalizes (kpCoveredRegularCell_contraction σ D hn hD hnp ha) ?_
  apply kpParabolicTriple_modulus B σ D hn (kpCoveredCellDiagonal σ a).val
  change projection σ (kpNthPowerLift σ n _) = _
  rw [projection_kpNthPowerLift, leviEmbedding_singletonLevi_eq_diagonalUnits, map_pow]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Trace with the inverse half modulus at the projected diagonal.
For a power lift the argument is the powered tuple. -/
def kpNormalizedCellTrace (a : T) (A : Module.End ℂ V) : ℂ :=
  ((kpDiagonalHalfModulus F a)⁻¹ : ℝ) * LinearMap.trace ℂ _ A

theorem kpNormalizedCellTrace_eq {a : T} (ha : StrictMono (fun i => v (a i : F)))
    (A : Module.End ℂ V) :
    kpNormalizedCellTrace a A =
      (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ) * LinearMap.trace ℂ _ A := by
  rw [kpNormalizedCellTrace, kpCellDiagonal_weyl ha]

/-- The trace of the indicator divided by the square root of the index is
the subgroup mass times the correspondingly normalized Jacquet trace. -/
theorem distribution_kpCell_of_index {L : Type} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [TotallyDisconnectedSpace L]
    [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsHaarMeasure]
    (π : Representation ℂ L V) (hπ : IsAdmissible π) (K : OpenSubgroup L) (hK : IsCompact (K : Set L))
    {U M W : Subgroup L} (hM : M ≤ Subgroup.normalizer U) (t : Subgroup.center M)
    (ht : IsIwahoriContraction K U M W t.val.val) {d : ℝ}
    (hd : (Nat.card (K ⧸ conjIntersectionSubgroup K t.val.val) : ℝ) = d ^ 2) :
    Character.distribution μ π hπ ((d : ℂ)⁻¹ • doubleCosetIndicator K hK t.val.val) =
      (μ.real (K : Set L) : ℂ) * (d : ℂ) *
        LinearMap.trace ℂ _ (elementaryJacquetAction π U M hM K.toSubgroup t) := by
  have := finite_quotient_conjIntersectionSubgroup K hK t.val.val
  have hm : (μ.real (K : Set L) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (ne_of_gt (K.isOpen.measure_pos μ ⟨1, K.one_mem⟩)) hK.measure_ne_top).ne'
  have he := distribution_kpContractingTest_jacquet μ K hK hM t π hπ ht Nat.one_pos
  have hc : (Nat.card (K ⧸ conjIntersectionSubgroup K t.val.val) : ℂ) = (d : ℂ) ^ 2 := by
    exact_mod_cast hd
  rw [kpContractingTest, pow_one, pow_one, map_smul, smul_eq_mul, hc] at he
  have hd0 : (d : ℂ) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hc
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne' hc
  rw [map_smul, smul_eq_mul, ← he, ← mul_assoc]
  congr 1
  rw [Measure.real] at hm ⊢
  field_simp

/-- Linear elementary trace for the subgroup with diagonal reduction. -/
theorem kpRegularCell_trace [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (π : Representation ℂ G V) (hπ : IsAdmissible π) {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    Character.distribution μ π hπ (kpRegularCellTest a) =
      (μ.real (I : Set G) : ℂ) * (kpWeylDiscriminantFactor (diagonalUnits a) : ℂ) *
        LinearMap.trace ℂ _ (elementaryJacquetAction π N ((B).leviSubgroup F)
          ((B).leviSubgroup_le_normalizer_unipotentSubgroup F) (I).toSubgroup (kpCellDiagonal a)) :=
  distribution_kpCell_of_index μ π hπ I ((B).isCompact_leviCongruenceOpenSubgroup F)
    ((B).leviSubgroup_le_normalizer_unipotentSubgroup F) (kpCellDiagonal a)
    (kpRegularCell_contraction ha) (kpRegularCell_index ha)

set_option maxHeartbeats 1500000 in
/-- On a genuine representation the counting-measure coefficient sum contributes
the cardinality of the kernel to the elementary trace. -/
theorem kpProjectedRegularCell_trace [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (hD : (I).toSubgroup ≤ D.base.toSubgroup) (hnp : n.Coprime (residueChar F))
    (ε : rootsOfUnity n F →* ℂˣ) (π : Representation ℂ σ.Extension V)
    (hε : ∀ z x, π (inl σ z) x = (ε z : ℂ) • x) {a : T} (ha : StrictMono (fun i => v (a i : F))) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (hπ : IsAdmissible π),
    Character.distribution μ π hπ (kpProjectedRegularCellTest σ D ε a) =
      (Fintype.card (rootsOfUnity n F) : ℂ) * ((μ.real (D.liftSubgroup I : Set σ.Extension) : ℂ) *
        (kpWeylDiscriminantFactor (diagonalUnits (a ^ n)) : ℂ) *
        LinearMap.trace ℂ _ (elementaryJacquetAction π (kpParabolicTriple σ D hn B).U
          (leviPreimage B σ) (kpParabolicTriple σ D hn B).normalizes (D.liftSubgroup I)
          (kpCoveredCellDiagonal σ a))) := by
  let _ := D.topology
  let _ := D.isTopologicalGroup
  let _ := D.t2Space
  let _ := D.locallyCompactSpace
  let _ := D.totallyDisconnectedSpace
  intro _ _ μ _ hπ
  rw [kpProjectedRegularCellTest, map_smul, smul_eq_mul, distribution_antiGenuineProjection μ π hπ _ _ hε]
  exact congrArg ((Fintype.card (rootsOfUnity n F) : ℂ) * ·)
    (distribution_kpCell_of_index μ π hπ (D.liftOpenSubgroup I)
      (D.isCompact_liftSubgroup I ((B).isCompact_leviCongruenceOpenSubgroup F))
      (kpParabolicTriple σ D hn B).normalizes (kpCoveredCellDiagonal σ a)
      (kpCoveredRegularCell_contraction σ D hn hD hnp ha) (kpCoveredRegularCell_index σ D hn hD hnp ha))

end Langlands.KazhdanPatterson
