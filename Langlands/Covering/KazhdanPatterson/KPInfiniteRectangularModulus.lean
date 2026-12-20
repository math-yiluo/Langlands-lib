import Langlands.Global.AdelicBlockDeterminantCharacter
import Langlands.Global.LocalModularCharacter.HaarScaleNorm
import Langlands.HarmonicAnalysis.FiniteProductMeasureScaling

/-! # Haar scaling of rectangular blocks over the infinite adeles -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal
open MeasureTheory MeasureTheory.Measure NumberField

namespace Langlands.KazhdanPatterson
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicBlockDeterminantCharacter
open Langlands.HarmonicAnalysis

variable (K : Type*) [Field K] [NumberField K] {a b : ℕ}

private def placeEval (v : InfinitePlace K) : InfiniteAdeles K →+* v.Completion :=
  Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v

/-- Regroup the entries of a matrix by infinite place. -/
def kpInfiniteRectangularCoordinates (a b : ℕ) :
    Matrix (Fin a) (Fin b) (InfiniteAdeles K) ≃ₜ+
      ((v : InfinitePlace K) → Matrix (Fin a) (Fin b) v.Completion) where
  toFun X v := X.map (placeEval K v)
  invFun X := Matrix.of fun i j v => X v i j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun v => continuous_matrix fun i j =>
    (continuous_apply v).comp (continuous_id.matrix_elem i j)
  continuous_invFun := continuous_matrix fun i j => continuous_pi fun v =>
    (continuous_apply v).matrix_elem i j

private def placeAbs (v : InfinitePlace K) : v.Completion →*₀ ℝ≥0 where
  toFun x := ‖x‖₊ ^ v.mult
  map_zero' := by rw [nnnorm_zero, zero_pow InfinitePlace.mult_ne_zero]
  map_one' := by rw [nnnorm_one, one_pow]
  map_mul' x y := by rw [nnnorm_mul, mul_pow]

omit [NumberField K] in
private theorem placeDet_ne_zero (g : InfiniteAdelicGL K a) (v : InfinitePlace K) :
    (g.val.map (placeEval K v)).det ≠ 0 := by
  change ((placeEval K v).mapMatrix g.val).det ≠ 0
  rw [← RingHom.map_det]
  exact ((Matrix.GeneralLinearGroup.det g).isUnit.map (placeEval K v)).ne_zero

private theorem prod_placeAbs_det (g : InfiniteAdelicGL K a) :
    (∏ v : InfinitePlace K, placeAbs K v (g.val.map (placeEval K v)).det) =
      (infiniteDeterminantNorm K a g : ℝ≥0) := by
  change (∏ v : InfinitePlace K, placeAbs K v ((placeEval K v).mapMatrix g.val).det) = _
  simp_rw [← RingHom.map_det]
  apply NNReal.eq
  rw [NNReal.coe_prod]
  change (∏ v : InfinitePlace K, ((‖g.val.det v‖₊ ^ v.mult : ℝ≥0) : ℝ)) =
    ∏ v : InfinitePlace K, ‖g.val.det v‖ ^ v.mult
  simp only [NNReal.coe_pow, coe_nnnorm]

omit [NumberField K] in
private theorem place_scale (v : InfinitePlace K)
    [MeasurableSpace (Matrix (Fin a) (Fin b) v.Completion)]
    [BorelSpace (Matrix (Fin a) (Fin b) v.Completion)]
    (μ : Measure (Matrix (Fin a) (Fin b) v.Completion)) [μ.IsAddHaarMeasure]
    (g : InfiniteAdelicGL K a) (h : InfiniteAdelicGL K b) :
    μ.map (fun X => g.val.map (placeEval K v) * X * h.val.map (placeEval K v)) =
      (placeAbs K v (g.val.map (placeEval K v)).det ^ b *
        placeAbs K v (h.val.map (placeEval K v)).det ^ a)⁻¹ • μ := by
  let : MeasurableSpace v.Completion := borel _
  let : BorelSpace v.Completion := ⟨rfl⟩
  have := infiniteCompletion_secondCountableTopology K v
  simpa only [Fintype.card_fin] using haarMeasure_map_rectangular
    (addHaar : Measure v.Completion) (placeAbs K v)
    (fun _ hx => infiniteCompletion_map_mul_left v addHaar hx) μ _ _
    (placeDet_ne_zero K g v) (placeDet_ne_zero K h v)

/-- The pushforward under left and right multiplication by invertible infinite
adelic matrices, for any normalization of additive Haar measure. -/
theorem kpInfiniteRectangular_map
    [MeasurableSpace (Matrix (Fin a) (Fin b) (InfiniteAdeles K))]
    [BorelSpace (Matrix (Fin a) (Fin b) (InfiniteAdeles K))]
    (μ : Measure (Matrix (Fin a) (Fin b) (InfiniteAdeles K))) [μ.IsAddHaarMeasure]
    (g : InfiniteAdelicGL K a) (h : InfiniteAdelicGL K b) :
    μ.map (fun X => g.val * X * h.val) =
      ((infiniteDeterminantNorm K a g : ℝ≥0) ^ b *
        (infiniteDeterminantNorm K b h : ℝ≥0) ^ a)⁻¹ • μ := by
  let M := fun v : InfinitePlace K => Matrix (Fin a) (Fin b) v.Completion
  let : ∀ v, MeasurableSpace (M v) := fun _ => borel _
  let : ∀ v, BorelSpace (M v) := fun _ => ⟨rfl⟩
  let : ∀ v, SecondCountableTopology (M v) := fun v => by
    have := infiniteCompletion_secondCountableTopology K v
    exact inferInstanceAs (SecondCountableTopology (Fin a → Fin b → v.Completion))
  let : ∀ v, LocallyCompactSpace (M v) := fun v =>
    inferInstanceAs (LocallyCompactSpace (Fin a → Fin b → v.Completion))
  let : ∀ v, OpensMeasurableSpace (M v) := fun _ => inferInstance
  let : BorelSpace ((v : InfinitePlace K) → M v) := Pi.borelSpace
  let ν : (v : InfinitePlace K) → Measure (M v) := fun _ => addHaar
  let : ∀ v, (ν v).IsAddHaarMeasure := fun _ => inferInstanceAs addHaar.IsAddHaarMeasure
  let : ∀ v, SigmaFinite (ν v) := fun _ => inferInstance
  let c : InfinitePlace K → ℝ≥0 := fun v => (placeAbs K v (g.val.map (placeEval K v)).det ^ b *
    placeAbs K v (h.val.map (placeEval K v)).det ^ a)⁻¹
  let f : (v : InfinitePlace K) → M v → M v := fun v X =>
    g.val.map (placeEval K v) * X * h.val.map (placeEval K v)
  have hf (v : InfinitePlace K) : Measurable (f v) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hs (v : InfinitePlace K) : (ν v).map (f v) = c v • ν v := place_scale K v (ν v) g h
  let : ∀ v, SigmaFinite ((ν v).map (f v)) := fun v => by rw [hs]; infer_instance
  have hprod : (Measure.pi ν).map (fun X v => f v (X v)) =
      ((infiniteDeterminantNorm K a g : ℝ≥0) ^ b *
        (infiniteDeterminantNorm K b h : ℝ≥0) ^ a)⁻¹ • Measure.pi ν := by
    rw [Measure.pi_map_pi (fun v => (hf v).aemeasurable)]
    simp_rw [hs]
    rw [pi_nnreal_smul]
    congr 1
    unfold c
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow,
      prod_placeAbs_det, prod_placeAbs_det]
  let e := kpInfiniteRectangularCoordinates K a b
  let ρ := (Measure.pi ν).map e.symm
  have : ρ.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map (Measure.pi ν)
  have he : Measurable e.symm := e.symm.continuous.measurable
  have hF : Measurable (fun (X : (v : InfinitePlace K) → M v) v => f v (X v)) :=
    measurable_pi_iff.mpr (fun v => (hf v).comp (measurable_pi_apply v))
  have ht : Measurable (fun X : Matrix (Fin a) (Fin b) (InfiniteAdeles K) => g.val * X * h.val) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hcoord : (fun X => g.val * X * h.val) ∘ e.symm = e.symm ∘ (fun X v => f v (X v)) := by
    funext X
    apply e.injective
    simp only [Function.comp_apply, ContinuousAddEquiv.apply_symm_apply]
    funext v
    change (g.val * e.symm X * h.val).map (placeEval K v) = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  let : LocallyCompactSpace (Matrix (Fin a) (Fin b) (InfiniteAdeles K)) :=
    inferInstanceAs (LocallyCompactSpace (Fin a → Fin b → InfiniteAdeles K))
  let : SecondCountableTopology (Matrix (Fin a) (Fin b) (InfiniteAdeles K)) :=
    e.toHomeomorph.secondCountableTopology
  have hu := isAddLeftInvariant_eq_smul μ ρ
  rw [hu, Measure.map_smul _ ht.aemeasurable, smul_comm]
  unfold ρ
  rw [Measure.map_map ht he, hcoord, ← Measure.map_map he hF, hprod,
    Measure.map_smul _ he.aemeasurable]

end Langlands.KazhdanPatterson
