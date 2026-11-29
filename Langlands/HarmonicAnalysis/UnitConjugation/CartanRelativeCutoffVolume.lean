import Langlands.Analysis.Local.NestedQuotientFiberBound
import Langlands.Analysis.Local.NormalSubgroupHaarModulus
import Langlands.Analysis.Local.QuotientCompactOpenOrbitProof
import Langlands.HarmonicAnalysis.UnitConjugation.CartanScalarAdjointBound
import Langlands.HarmonicAnalysis.UnitConjugation.CartanScalarUnitSize
import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientConjugation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Logarithmic mass of relative regular stabilizer cutoffs -/

noncomputable section

namespace Langlands.QuotientIntegration

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map from a subgroup's quotient by the relative center to the
ambient quotient by the center. -/
def relativeCentralQuotientMap (H : Subgroup G) :
    LeftQuotient ((Subgroup.center G).subgroupOf H) → G ⧸ Subgroup.center G :=
  normalLeftQuotientHomeomorph (Subgroup.center G) ∘
    relativeLeftQuotientMap (Subgroup.center G) H 1

omit [IsTopologicalGroup G] in
@[simp]
theorem relativeCentralQuotientMap_mk (H : Subgroup G) (h : H) :
    relativeCentralQuotientMap H (leftQuotientMap ((Subgroup.center G).subgroupOf H) h) =
      ((h : G) : G ⧸ Subgroup.center G) := by
  unfold relativeCentralQuotientMap
  rw [Function.comp_apply, relativeLeftQuotientMap_mk, mul_one]
  rfl

theorem continuous_relativeCentralQuotientMap (H : Subgroup G) :
    Continuous (relativeCentralQuotientMap H) :=
  (normalLeftQuotientHomeomorph _).continuous.comp
    (continuous_relativeLeftQuotientMap _ H 1)

end Langlands.QuotientIntegration

namespace Langlands.HarmonicAnalysis.UnitConjugation

open IdempotentCentralizer MeasureTheory QuotientIntegration Set
open scoped ENNReal

universe u v

/-- A regular stabilizer modulo the center has norm-cutoff mass bounded
by a fixed power of the logarithm of the ambient norm radius. -/
def CartanRelativeCutoffVolumeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
      [IsSemisimpleRing A] [IsModuleTopology F A],
    ∀ x ∈ regularSet F A,
      let H := conjugationCentralizer x
      let R := (Subgroup.center Aˣ).subgroupOf H
      ∀ [MeasurableSpace (LeftQuotient R)] [BorelSpace (LeftQuotient R)]
        (ν : Measure (LeftQuotient R)) [IsFiniteMeasureOnCompacts ν],
        (∀ h : H, MeasurePreserving (rightTranslate R h) ν ν) →
        ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
          ν (relativeCentralQuotientMap H ⁻¹' (QuotientGroup.mk '' unitNormCutoff r)) ≤
            ENNReal.ofReal (C * (1 + Real.log r) ^ d)

set_option maxHeartbeats 850000 in
theorem cartanRelativeCutoffVolume : CartanRelativeCutoffVolumeStatement.{u, v} := by
  classical
  intro F _ _ _ _ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  intro A _ _ _ _ _ x hx H R _ _ ν _ hInv
  let Q := Aˣ ⧸ Subgroup.center Aˣ
  let QH := LeftQuotient R
  have hRclosed : IsClosed (R : Set H) := by
    have hZ : (Subgroup.center Aˣ : Set Aˣ) = ⋂ a : Aˣ, {b | a * b = b * a} := by
      ext b
      simp [Subgroup.mem_center_iff]
    change IsClosed ((Subtype.val : H → Aˣ) ⁻¹' (Subgroup.center Aˣ : Set Aˣ))
    rw [hZ]
    exact (isClosed_iInter fun a => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)).preimage continuous_subtype_val
  have : T2Space QH := leftQuotient_t2Space R hRclosed
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
  let π := Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha))
  have hπ : 1 < ‖(π : F)‖ := ha
  obtain ⟨I, hI, p, hp, _, hpx, T, hT, hTH, hCover⟩ := cartanScalarCoordinates F A x hx π hπ
  let : Fintype I := hI
  obtain ⟨T₀, hT₀⟩ := hT.exists_bound_of_continuousOn Langlands.Archimedean.continuous_unitHeight.continuousOn
  let Tcap := max 1 T₀
  have hTcap : 1 ≤ Tcap := le_max_left _ _
  have hSize (t : Aˣ) (ht : t ∈ T) : Langlands.Archimedean.unitHeight t ≤ Tcap :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hT₀ t ht).trans (le_max_right _ _))
  let T' := (Subtype.val : H → Aˣ) ⁻¹' T
  have hT' : IsCompact T' := _root_.Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    hT (fun t ht => ⟨⟨t, hTH ht⟩, rfl⟩)
  let K := leftQuotientMap R '' T'
  have hK : IsCompact K := hT'.image (leftQuotient_isOpenQuotientMap R).continuous
  let d := Fintype.card I
  let q := ‖(π : F)‖
  have hq : 1 < q := hπ
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let E := (Real.log q + 2 * Real.log Tcap + 2) / Real.log q
  have hE : 0 ≤ E := div_nonneg (by linarith [Real.log_nonneg hTcap]) hlogq.le
  let B := 1 + (d : ℝ) * E
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := B ^ d * (ν K).toReal
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg hB _) ENNReal.toReal_nonneg
  refine ⟨C, d, hC, fun r hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let U := (Tcap * r) ^ 2
  have hU : 1 ≤ U := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hTcap hr)
  obtain ⟨D₀, hD₀, hD₁⟩ := exists_nat_pow_near hU hq
  let D := D₀ + 1
  have hDlo : U ≤ q ^ D := hD₁.le
  have hDhi : q ^ D ≤ q * U := by
    rw [show D = D₀ + 1 from rfl, pow_succ']
    exact mul_le_mul_of_nonneg_left hD₀ hq0.le
  have hDLog := Real.log_le_log (pow_pos hq0 _) hDhi
  rw [Real.log_pow, Real.log_mul hq0.ne' (zero_lt_one.trans_le hU).ne'] at hDLog
  have hUR : Real.log U = 2 * (Real.log Tcap + Real.log r) := by
    rw [show U = (Tcap * r) ^ 2 from rfl, Real.log_pow,
      Real.log_mul (zero_lt_one.trans_le hTcap).ne' hr0.ne']
    norm_num
  rw [hUR] at hDLog
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hExp : (D : ℝ) ≤ E * (1 + Real.log r) := by
    apply le_of_mul_le_mul_right _ hlogq
    have hElog : E * Real.log q = Real.log q + 2 * Real.log Tcap + 2 :=
      div_mul_cancel₀ _ hlogq.ne'
    rw [mul_right_comm E, hElog]
    have h0 := mul_nonneg (add_nonneg hlogq.le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg hTcap))) hlogr
    nlinarith only [hDLog, h0]
  let V := relativeCentralQuotientMap H ⁻¹' (QuotientGroup.mk '' unitNormCutoff r : Set Q)
  let Box := I → Fin (d * D + 1)
  have hScalar (m : I → ℤ) : idempotentScalarUnits F hp (fun i => π ^ m i) ∈ H := by
    apply (mem_conjugationCentralizer_iff x _).2
    change Commute (idempotentScalarUnits F hp (fun i => π ^ m i) : A) x
    rw [idempotentScalarUnits_val]
    exact Commute.sum_left Finset.univ _ x fun i _ => (hpx i).smul_left _
  let u (m : Box) : H := ⟨idempotentScalarUnits F hp (fun i => π ^ ((m i).val : ℤ)),
    hScalar (fun i => (m i).val)⟩
  let W (m : Box) : Set QH := (rightTranslate R (u m)⁻¹) ⁻¹' K
  have hVol (m : Box) : ν (W m) = ν K := (hInv (u m)⁻¹).measure_preimage
    hK.isClosed.measurableSet.nullMeasurableSet
  have hSub : V ⊆ ⋃ m : Box, W m := by
    intro s hs
    induction s using Quotient.inductionOn with
    | h h =>
      change (relativeCentralQuotientMap H (leftQuotientMap R h)) ∈
        (QuotientGroup.mk '' unitNormCutoff r : Set Q) at hs
      rw [relativeCentralQuotientMap_mk] at hs
      obtain ⟨v, hv, hvQ⟩ := hs
      have hvSize : Langlands.Archimedean.unitHeight v ≤ r := (unitSize_le_iff v).2 ⟨hr, hv⟩
      obtain ⟨t, ht, n, hh⟩ := hCover (h : Aˣ) h.property
      let y := idempotentScalarUnits F hp (fun i => π ^ n i)
      let v' := t⁻¹ * v
      have hv'Size : Langlands.Archimedean.unitHeight v' ≤ Tcap * r := (Langlands.Archimedean.unitHeight_mul_le _ _).trans <| by
        rw [Langlands.Archimedean.unitHeight_inv]
        exact mul_le_mul (hSize t ht) hvSize (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight _))
          (zero_le_one.trans hTcap)
      have hQ : (y : Q) = (v' : Q) := by
        have hvh : (v : Q) = ((h : Aˣ) : Q) := hvQ
        have hty : (h : Aˣ) = t * y := hh
        calc
          (y : Q) = ((t⁻¹ * (t * y) : Aˣ) : Q) := by rw [inv_mul_cancel_left]
          _ = (v' : Q) := by
            change ((t⁻¹ * (t * y) : Aˣ) : Q) = ((t⁻¹ * v : Aˣ) : Q)
            rw [← hty, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hvh]
      have hAdj (w : Aˣ) (hw : Langlands.Archimedean.unitHeight w ≤ Tcap * r) (X : A) :
          ‖conjugationLinearEquiv F w X‖ ≤ q ^ D * ‖X‖ := by
        exact (norm_conj_le_unitSize_sq w X).trans <| mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight w)) hw 2).trans hDlo) (norm_nonneg _)
      have hApply (X : A) : conjugationLinearEquiv F y X = conjugationLinearEquiv F v' X :=
        congrArg (fun g : Q => centralQuotientConjugation F g X) hQ
      have hApplyInv (X : A) :
          conjugationLinearEquiv F y⁻¹ X = conjugationLinearEquiv F v'⁻¹ X := by
        have hqInv : ((y⁻¹ : Aˣ) : Q) = ((v'⁻¹ : Aˣ) : Q) := by
          rw [QuotientGroup.mk_inv, QuotientGroup.mk_inv, hQ]
        exact congrArg (fun g : Q => centralQuotientConjugation F g X) hqInv
      obtain ⟨z, hz, m, hm, hy⟩ := cartanScalarAdjointBound F hp π hπ n D
        (fun X => by rw [hApply X]; exact hAdj v' hv'Size X)
        (fun X => by rw [hApplyInv X]; exact hAdj v'⁻¹ (by rwa [Langlands.Archimedean.unitHeight_inv]) X)
      let k : Box := fun i => ⟨(m i).toNat, by
        dsimp only [d]
        have h := (hm i).2
        omega⟩
      have hk (i : I) : ((k i).val : ℤ) = m i := Int.toNat_of_nonneg (hm i).1
      let tH : H := ⟨t, hTH ht⟩
      have hZ := (mem_conjugationCentralizer_iff x z).2 (commute_of_mem_center_units F z hz x)
      let zH : R := ⟨⟨z, hZ⟩, hz⟩
      have hRep : h = zH.val * (tH * u k) := by
        apply Subtype.ext
        change (h : Aˣ) = z * (t * idempotentScalarUnits F hp (fun i => π ^ ((k i).val : ℤ)))
        simp_rw [hk]
        rw [hh, hy, ← mul_assoc, Subgroup.mem_center_iff.mp hz t, mul_assoc]
      exact mem_iUnion.mpr ⟨k, by
        change rightTranslate R (u k)⁻¹ (leftQuotientMap R h) ∈ K
        rw [hRep, leftQuotientMap_subgroup_mul]
        change leftQuotientMap R (tH * u k * (u k)⁻¹) ∈ K
        rw [mul_inv_cancel_right]
        exact ⟨tH, ht, rfl⟩⟩
  have hCard : (Fintype.card Box : ℝ) ≤ (B * (1 + Real.log r)) ^ d := by
    have h := mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    have hCount : (d : ℝ) * D + 1 ≤ B * (1 + Real.log r) := by
      dsimp only [B]
      nlinarith only [h, hlogr]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    exact pow_le_pow_left₀ (by positivity) hCount _
  calc
    ν V ≤ ∑' m : Box, ν (W m) := (measure_mono hSub).trans (measure_iUnion_le W)
    _ = (Fintype.card Box : ℝ≥0∞) * ν K := by
      simp only [hVol, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((B * (1 + Real.log r)) ^ d) * ν K := by
      rw [← ENNReal.ofReal_natCast]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hCard) _
    _ = ENNReal.ofReal (C * (1 + Real.log r) ^ d) := by
      rw [← ENNReal.ofReal_toReal hK.measure_ne_top, ← ENNReal.ofReal_mul (by positivity), mul_pow]
      congr 1
      dsimp only [C]
      ring

end Langlands.HarmonicAnalysis.UnitConjugation
