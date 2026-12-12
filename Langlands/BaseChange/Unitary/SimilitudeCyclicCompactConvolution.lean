import Langlands.BaseChange.CyclicProductConvolution
import Langlands.BaseChange.Unitary.SimilitudeCyclicCompactConvolutionStatement
import Mathlib.MeasureTheory.Group.Prod

/-! # Weighted integrals along cyclic multiplication of compact groups -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.BaseChange

section OrderedProduct

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]

/-- In ordered-product coordinates, product Haar is Haar in the total product and
product Haar in the remaining entries. -/
theorem measurePreserving_splitProductFiberChart (ν : Measure K) [SigmaFinite ν]
    [ν.IsMulLeftInvariant] (m : ℕ) :
    MeasurePreserving (splitProductFiberChart m)
      (ν.prod (Measure.pi fun _ : Fin m => ν)) (Measure.pi fun _ : Fin (m + 1) => ν) := by
  let ν₀ := Measure.pi fun _ : Fin m => ν
  let P (w : Fin m → K) := (List.ofFn w).prod
  have hP : Continuous P := by
    simpa only [P, ← List.ofFn_id, List.map_ofFn, Function.comp_id] using
      continuous_list_prod (f := fun i : Fin m => fun w : Fin m → K => w i)
        (List.ofFn id) (fun i _ => continuous_apply i)
  have hshear : MeasurePreserving (fun p : (Fin m → K) × K => (p.1, (P p.1)⁻¹ * p.2))
      (ν₀.prod ν) (ν₀.prod ν) :=
    (MeasurePreserving.id ν₀).skew_product
      (((hP.comp continuous_fst).inv.mul continuous_snd).measurable)
      (Filter.Eventually.of_forall fun w => map_mul_left_eq_self ν ((P w)⁻¹))
  have hins := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) (Fin.last m)).symm
  have hs : MeasurePreserving (Prod.swap : K × (Fin m → K) → _) (ν.prod ν₀) (ν₀.prod ν) :=
    Measure.measurePreserving_swap
  have ht : MeasurePreserving (Prod.swap : (Fin m → K) × K → _) (ν₀.prod ν) (ν.prod ν₀) :=
    Measure.measurePreserving_swap
  convert hins.comp (ht.comp (hshear.comp hs)) using 1
  funext ⟨y, w⟩
  simp [Function.comp_def, splitProductFiberChart_apply, Fin.snocEquiv, P]

variable [CompactSpace K] [T2Space K]

/-- Pushing a product of tests along ordered multiplication integrates the
fiber convolution against the same weight. -/
theorem integral_splitTensor_orderedProduct (ν : Measure K) [IsFiniteMeasure ν]
    [ν.IsMulLeftInvariant] {m : ℕ} (f : Fin (m + 1) → K → ℂ) (hf : ∀ i, Continuous (f i))
    (q : K → ℂ) (hq : Continuous q) :
    (∫ x, (∏ i, f i (x i)) * q (List.ofFn x).prod ∂Measure.pi (fun _ : Fin (m + 1) => ν)) =
      ∫ y, splitFiberConvolution ν f y * q y ∂ν := by
  let e := (splitProductFiberChart (G := K) m).toMeasurableEquiv
  let ν₀ := Measure.pi fun _ : Fin m => ν
  let ν₁ := Measure.pi fun _ : Fin (m + 1) => ν
  let F (x : Fin (m + 1) → K) := (∏ i, f i (x i)) * q (List.ofFn x).prod
  have hc : Continuous F :=
    (continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)).mul
      (hq.comp (continuous_fst.comp (splitProductFiberChart m).symm.continuous))
  have hF : Integrable F ν₁ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : MeasurePreserving e (ν.prod ν₀) ν₁ := measurePreserving_splitProductFiberChart ν m
  change (∫ x, F x ∂ν₁) = _
  calc
    _ = ∫ p, F (e p) ∂ν.prod ν₀ := (hm.integral_comp e.measurableEmbedding F).symm
    _ = ∫ y, ∫ w, F (e (y, w)) ∂ν₀ ∂ν :=
      integral_prod _ ((hm.integrable_comp_emb e.measurableEmbedding).mpr hF)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [splitFiberConvolution, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with w
      have h := congrArg Prod.fst ((splitProductFiberChart (G := K) m).symm_apply_apply (y, w))
      change (List.ofFn (splitProductFiberChart m (y, w))).prod = y at h
      change (∏ i, f i (splitProductFiberChart m (y, w) i)) *
        q (List.ofFn (splitProductFiberChart m (y, w))).prod = _
      rw [h]

end OrderedProduct

/-- Repeating an idempotent continuous test at every coordinate of a nonempty
cycle gives back that test under pushforward by the ordered product. -/
theorem integral_cyclicProduct_idempotent (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [SecondCountableTopology K] [T2Space K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] : CyclicProductIdempotentPushforward K := by
  intro ν _ l hl f hf hid q hq
  have hc (m : ℕ) : splitFiberConvolution ν (fun _ : Fin (m + 1) => f) = f := by
    induction m with
    | zero => exact funext (splitFiberConvolution_zero ν _)
    | succ m ih =>
      funext y
      rw [splitFiberConvolution_succ ν _ (fun _ => hf)
        (fun _ => HasCompactSupport.of_compactSpace f)]
      change Hecke.convolutionIntegral ν f
        (splitFiberConvolution ν (fun _ : Fin (m + 1) => f)) y = _
      rw [ih, hid]
  cases l with
  | zero => exact (Nat.not_lt_zero _ hl).elim
  | succ m =>
    rw [integral_splitTensor_orderedProduct ν (fun _ : Fin (m + 1) => f) (fun _ => hf) q hq, hc]

end Langlands.BaseChange
