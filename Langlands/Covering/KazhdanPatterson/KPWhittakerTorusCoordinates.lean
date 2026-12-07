import Langlands.Covering.KazhdanPatterson.KPWhittakerRankOneIntegral
import Langlands.Covering.KazhdanPatterson.KPRankOneComparison
import Langlands.Covering.KazhdanPatterson.KPRankOneResidueExpansion

/-! # The simple intertwiner in the torus evaluation coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- Evaluation at a covered torus element in the inducing representation. -/
def torusEvaluation (b : T̃) :
    letI := D.topology
    Induction.SmoothFunctions P.subgroup (characterRepresentation P.character) →ₗ[ℂ] ℂ := by
  let : TopologicalSpace σ.Extension := D.topology
  exact { toFun := fun v => v.val.val b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem scalarValue_torusEvaluation (f : letI := D.topology; (P.principalSeries hn).obj)
    (b : T̃) (x : σ.Extension) :
    P.scalarValue hn f (b.val * x) =
      (((kpTorusHalfModulus σ D hn b : ℝ≥0) : ℝ) : ℂ) *
        P.torusEvaluation b
          (letI := D.topology
           Induction.eval (kpBorel σ) (kpBorelInducing σ D hn ε P.torusRepresentation) f x) :=
  P.scalarValue_torus_mul hn f b x

end KPPrincipalSeriesCharacter

private theorem kpTorusHalfModulus_simpleSwap (i : Fin r) {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i)) (b : T̃) :
    let b' := torusPermutationConj σ hg b
    let t := torusUnits σ b
    let d := ((t i.castSucc : F))⁻¹ * (t i.succ : F)
    (kpTorusHalfModulus σ D hn b : ℝ≥0) =
      (kpTorusHalfModulus σ D hn b' : ℝ≥0) * (BaseChange.residueAbsoluteNNReal F d)⁻¹ := by
  intro b' t d
  rw [kpTorusHalfModulus_eq_mul hn hg b t (projection_eq_diagonalUnits_torusUnits σ b)]
  congr 1
  rw [Fintype.prod_unique]
  change (((LocalFieldData.ofInstances F).normalizedAbsUnits (t i.castSucc) /
    (LocalFieldData.ofInstances F).normalizedAbsUnits (t i.succ) : ℝ≥0ˣ) : ℝ≥0) = _
  rw [Units.val_div_eq_div_val, normalizedAbsUnits_val, normalizedAbsUnits_val, show
    d = ((t i.castSucc : F))⁻¹ * (t i.succ : F) from rfl, map_mul, map_inv₀, mul_inv,
    inv_inv, div_eq_mul_inv]

set_option maxHeartbeats 800000 in
/-- The absolute integral of a simple intertwiner at a torus coordinate of
its output uses the Weyl pullback of that coordinate in the source.
The Haar scaling cancels the quotient of the two inducing moduli. -/
theorem kpSimpleIntertwiningIntegral_torusEvaluation (P : KPPrincipalSeriesCharacter σ D ε)
    (i : Fin r) {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃) :
    letI := D.topology
    letI : MeasurableSpace F := borel F
    let b' := torusPermutationConj σ hg b
    let Q := P.weylTwist hg
    let evalP := Induction.eval (kpBorel σ) (kpBorelInducing σ D hn ε P.torusRepresentation)
    let evalQ := Induction.eval (kpBorel σ) (kpBorelInducing σ D hn ε Q.torusRepresentation)
    ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
      let a (t : F) := P.torusEvaluation b' (evalP f
        (g⁻¹ * (kpWhittakerSimpleRoot σ D hn i t : σ.Extension) * x))
      Integrable a μF ∧ Q.torusEvaluation b (evalQ (I f) x) = ∫ t, a t ∂μF := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : μF.IsAddHaarMeasure := hμF
  intro b' Q evalP evalQ f x a
  let t := torusUnits σ b
  let d := ((t i.castSucc : F))⁻¹ * (t i.succ : F)
  have hd : d ≠ 0 := mul_ne_zero (inv_ne_zero (t i.castSucc).ne_zero) (t i.succ).ne_zero
  let δ (v : T̃) : ℂ := (((kpTorusHalfModulus σ D hn v : ℝ≥0) : ℝ) : ℂ)
  have hδ0 (v : T̃) : δ v ≠ 0 := by
    change (((kpTorusHalfModulus σ D hn v : ℝ≥0) : ℝ) : ℂ) ≠ 0
    exact_mod_cast (kpTorusHalfModulus σ D hn v).ne_zero
  let φ (y : σ.Extension) := P.scalarValue hn f (g⁻¹ * y * (b.val * x))
  have hpt (y : F) : φ (kpWhittakerSimpleRoot σ D hn i y) = δ b' * a (d * y) := by
    have hb : projection σ b.val⁻¹ = diagonalUnits t⁻¹ := by
      rw [map_inv, projection_eq_diagonalUnits_torusUnits, map_inv]
    have hc := conj_kpTransvectionPowerLift_of_diagonal σ hb (simpleSwap_castSucc_ne_succ i) y
    have harg : ((t⁻¹ i.castSucc : Fˣ) : F) * y * (((t⁻¹ i.succ)⁻¹ : Fˣ) : F) = d * y := by
      simp only [Pi.inv_apply, inv_inv, Units.val_inv_eq_inv_val, d]
      ring
    rw [inv_inv, harg] at hc
    have hgroup : g⁻¹ * (kpWhittakerSimpleRoot σ D hn i y : σ.Extension) * (b.val * x) =
        b'.val * (g⁻¹ * (kpWhittakerSimpleRoot σ D hn i (d * y) : σ.Extension) * x) := by
      rw [torusPermutationConj_apply_coe σ hg, kpWhittakerSimpleRoot_coe,
        kpWhittakerSimpleRoot_coe, ← hc]
      group
    exact (congrArg (P.scalarValue hn f) hgroup).trans (P.scalarValue_torusEvaluation hn f b' _)
  obtain ⟨hint, hval⟩ := hI f (b.val * x)
  have hφ := (integrable_kpInversionMeasure_simpleSwap D hn i hg μF φ).mp hint
  have hscale : Integrable (fun y => a (d * y)) μF :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (hδ0 b')) _).mp
      (hφ.congr (Filter.Eventually.of_forall hpt))
  have ha : Integrable a μF := by
    have h := integrable_comp_mul_left_residueAbs μF d⁻¹ (inv_ne_zero hd) hscale
    simpa only [← mul_assoc, mul_inv_cancel₀ hd, one_mul] using h
  refine ⟨ha, mul_left_cancel₀ (hδ0 b) ?_⟩
  have hδ : δ b = δ b' * ((LocalField.residueNormalizedAbsoluteValue F d : ℝ) : ℂ)⁻¹ := by
    have h : (kpTorusHalfModulus σ D hn b : ℝ≥0) =
        (kpTorusHalfModulus σ D hn b' : ℝ≥0) * (BaseChange.residueAbsoluteNNReal F d)⁻¹ :=
      kpTorusHalfModulus_simpleSwap hn i hg b
    change (((kpTorusHalfModulus σ D hn b : ℝ≥0) : ℝ) : ℂ) =
      (((kpTorusHalfModulus σ D hn b' : ℝ≥0) : ℝ) : ℂ) *
        ((BaseChange.residueAbsoluteNNReal F d : ℝ) : ℂ)⁻¹
    simpa only [NNReal.coe_mul, NNReal.coe_inv, Complex.ofReal_mul, Complex.ofReal_inv] using
      congrArg (fun z : ℝ≥0 => ((z : ℝ) : ℂ)) h
  calc
    _ = Q.scalarValue hn (I f) (b.val * x) :=
      (Q.scalarValue_torusEvaluation hn (I f) b x).symm
    _ = ∫ y, φ (kpWhittakerSimpleRoot σ D hn i y) ∂μF :=
      hval.trans (integral_kpInversionMeasure_simpleSwap D hn i hg μF φ)
    _ = ∫ y, δ b' * a (d * y) ∂μF :=
      integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_residueAbs μF d hd a, hδ, mul_assoc]

set_option maxHeartbeats 1000000 in
open Classical in
/-- The truncated Jacquet integral of the actual simple intertwiner at a torus
coordinate on the output. The right-hand side uses the Weyl pullback coordinate
and the covered Gauss diagonal on the input. -/
theorem kpTruncatedJacquetIntegral_simpleIntertwining
    (P : KPPrincipalSeriesCharacter σ D ε) (ψ : UnitaryAdditiveCharacter F)
    (i : Fin r) {g w : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (hw : projection σ w = permutation (r + 1) F Fin.revPerm)
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃) :
    letI := D.topology
    letI : MeasurableSpace F := borel F
    letI : T2Space σ.Extension := D.t2Space
    let U := kpWhittakerSubgroup σ D hn
    let θ := kpWhittakerSmoothCharacter σ D hn ψ
    let Q := P.weylTwist hg
    let b' := torusPermutationConj σ hg b
    let ρP := kpBorelInducing σ D hn ε P.torusRepresentation
    let ρQ := kpBorelInducing σ D hn ε Q.torusRepresentation
    ∀ [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsMulLeftInvariant μ]
        [IsFiniteMeasureOnCompacts μ] (K : OpenSubgroup U) (hK : IsCompact (K : Set U))
        (f : (P.principalSeries hn).obj),
      Function.support (fun q : U => Induction.eval (kpBorel σ) ρP f (w⁻¹ * (q : σ.Extension))) ⊆
        (K : Set U) →
      truncatedJacquetIntegral ρQ θ w μ K hK (Q.torusEvaluation b) (I f) =
        ∫ t, if ht : t = 0 then 0 else
          (K : Set U).indicator (fun _ => ψ.complex t⁻¹ *
            ∫ q, jacquetCellIntegrand ρP θ w
              ((P.torusEvaluation b').comp
                (ρP (kpSimpleWhittakerGaussFactor σ hn i g hg (Units.mk0 t ht)))) f q ∂μ)
            (kpWhittakerSimpleRoot σ D hn i.rev t⁻¹) ∂μF := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : MeasurableSpace F := borel F
  let : T2Space σ.Extension := D.t2Space
  intro U θ Q b' ρP ρQ _ _ μ _ _ K hK f hsupp
  let a := kpRankOneJacquetIntegrand σ D hn ε P.torusRepresentation ψ i g w
    (P.torusEvaluation b') f
  have h (q : U) :=
    kpSimpleIntertwiningIntegral_torusEvaluation hn P i hg μF hμF I hI b f (w⁻¹ * (q : σ.Extension))
  calc
    _ = ∫ q in (K : Set U), (∫ t, a t q ∂μF) ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun q => ?_
      exact (congrArg ((θ.toMonoidHom q⁻¹ : ℂ) * ·) (h q).2).trans
        (integral_const_mul (θ.toMonoidHom q⁻¹ : ℂ) _).symm
    _ = _ := setIntegral_integral_kpRankOneJacquetIntegrand σ D hn ε P.torusRepresentation
      ψ i hg hw μ μF hnull K hK (P.torusEvaluation b') f hsupp
      (fun q _ => (h q).1.const_mul (θ.toMonoidHom q⁻¹ : ℂ))

end Langlands.KazhdanPatterson
