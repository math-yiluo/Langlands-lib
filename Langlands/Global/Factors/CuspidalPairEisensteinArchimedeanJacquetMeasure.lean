import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetPlaces

/-! # The archimedean open-cell Haar measure and its local factors

The archimedean matrices `M_((t+1)×(r+1))(F_∞)` are identified, as a topological additive
group, with the product of the matrix spaces at the real and complex places. Under this
identification the Haar measure `archimedeanOpenCellHaar` is a positive multiple of the product
of the local Haar measures, so integrals of products of local functions factor. See the paired
Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open scoped Matrix.Norms.Operator

namespace Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet

open NumberField MeasureTheory

variable {F : Type u} [Field F] [NumberField F]

set_option linter.unusedSectionVars false

local notation "RP" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "CP" => {v : InfinitePlace F // InfinitePlace.IsComplex v}

variable (r t : ℕ)

local notation "EM" => Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F)
local notation "MR" => Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ
local notation "MC" => Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ

theorem continuous_realPlaceHom (v : RP) : Continuous (realPlaceHom (F := F) v) :=
  (continuous_apply v).comp (continuous_fst.comp (continuous_infiniteAdeleCoordinates F))

theorem continuous_complexPlaceHom (w : CP) : Continuous (complexPlaceHom (F := F) w) :=
  (continuous_apply w).comp (continuous_snd.comp (continuous_infiniteAdeleCoordinates F))

/-- The components of an archimedean matrix at the real and complex places. -/
def matrixComponentsAddEquiv :
    Matrix (Fin (t + 1)) (Fin (r + 1)) (InfiniteAdeles F) ≃+
      ((RP → Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) ×
        (CP → Matrix (Fin (t + 1)) (Fin (r + 1)) ℂ)) where
  toFun X := (fun v => realMatrixComponent v X, fun w => complexMatrixComponent w X)
  invFun p := fun i j => (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
    ((fun v => p.1 v i j), (fun w => p.2 w i j))
  left_inv X := by
    funext i j
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  right_inv p := by
    refine Prod.ext (funext fun v => ?_) (funext fun w => ?_)
    · ext i j
      change ((InfiniteAdeleRing.ringEquiv_mixedSpace F)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm _)).1 v = p.1 v i j
      rw [RingEquiv.apply_symm_apply]
    · ext i j
      change ((InfiniteAdeleRing.ringEquiv_mixedSpace F)
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm _)).2 w = p.2 w i j
      rw [RingEquiv.apply_symm_apply]
  map_add' X Y := by
    refine Prod.ext (funext fun v => ?_) (funext fun w => ?_)
    · ext i j
      exact map_add (realPlaceHom v) (X i j) (Y i j)
    · ext i j
      exact map_add (complexPlaceHom w) (X i j) (Y i j)

theorem continuous_matrixComponentsAddEquiv :
    Continuous (matrixComponentsAddEquiv (F := F) r t) :=
  (continuous_pi fun v => continuous_id.matrix_map (continuous_realPlaceHom v)).prodMk
    (continuous_pi fun w => continuous_id.matrix_map (continuous_complexPlaceHom w))

theorem continuous_matrixComponentsAddEquiv_symm :
    Continuous (matrixComponentsAddEquiv (F := F) r t).symm :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_infiniteAdeleCoordinates_symm F).comp
      ((continuous_pi fun v => (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply v).comp continuous_fst))).prodMk
      (continuous_pi fun w => (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_apply w).comp continuous_snd))))

section Local

/-- `LocalJacquet.openCellHaar ℝ r t` is an additive Haar measure. -/
theorem isAddHaarMeasure_openCellHaar_real :
    letI : MeasurableSpace MR := borel _
    (LocalJacquet.openCellHaar ℝ r t).IsAddHaarMeasure := by
  unfold LocalJacquet.openCellHaar
  infer_instance

/-- `LocalJacquet.openCellHaar ℂ r t` is an additive Haar measure. -/
theorem isAddHaarMeasure_openCellHaar_complex :
    letI : MeasurableSpace MC := borel _
    (LocalJacquet.openCellHaar ℂ r t).IsAddHaarMeasure := by
  unfold LocalJacquet.openCellHaar
  infer_instance

theorem sigmaFinite_openCellHaar_real :
    letI : MeasurableSpace MR := borel _
    SigmaFinite (LocalJacquet.openCellHaar ℝ r t) := by
  let _ : MeasurableSpace MR := borel _
  have := isAddHaarMeasure_openCellHaar_real r t
  have : SigmaCompactSpace MR :=
    inferInstanceAs (SigmaCompactSpace (Fin (t + 1) → Fin (r + 1) → ℝ))
  exact Measure.IsAddHaarMeasure.sigmaFinite _

theorem sigmaFinite_openCellHaar_complex :
    letI : MeasurableSpace MC := borel _
    SigmaFinite (LocalJacquet.openCellHaar ℂ r t) := by
  let _ : MeasurableSpace MC := borel _
  have := isAddHaarMeasure_openCellHaar_complex r t
  have : SigmaCompactSpace MC :=
    inferInstanceAs (SigmaCompactSpace (Fin (t + 1) → Fin (r + 1) → ℂ))
  exact Measure.IsAddHaarMeasure.sigmaFinite _

variable {ι : Type*} [Fintype ι]

/-- A product of integrable functions of the coordinates is integrable for the product of the
real open-cell Haar measures. -/
theorem integrable_pi_real (g : ι → MR → ℂ)
    (hg : ∀ i, letI : MeasurableSpace MR := borel _;
      Integrable (g i) (LocalJacquet.openCellHaar ℝ r t)) :
    letI : MeasurableSpace MR := borel _
    Integrable (fun p : ι → MR => ∏ i : ι, g i (p i))
      (Measure.pi fun _ : ι => LocalJacquet.openCellHaar ℝ r t) := by
  let _ : MeasurableSpace MR := borel _
  have := sigmaFinite_openCellHaar_real r t
  exact Integrable.fintype_prod (f := g) (μ := fun _ : ι => LocalJacquet.openCellHaar ℝ r t) hg

/-- A product of integrable functions of the coordinates is integrable for the product of the
complex open-cell Haar measures. -/
theorem integrable_pi_complex (g : ι → MC → ℂ)
    (hg : ∀ i, letI : MeasurableSpace MC := borel _;
      Integrable (g i) (LocalJacquet.openCellHaar ℂ r t)) :
    letI : MeasurableSpace MC := borel _
    Integrable (fun p : ι → MC => ∏ i : ι, g i (p i))
      (Measure.pi fun _ : ι => LocalJacquet.openCellHaar ℂ r t) := by
  let _ : MeasurableSpace MC := borel _
  have := sigmaFinite_openCellHaar_complex r t
  exact Integrable.fintype_prod (f := g) (μ := fun _ : ι => LocalJacquet.openCellHaar ℂ r t) hg

/-- Fubini for a product of functions of the coordinates, real open cells. -/
theorem integral_pi_real (g : ι → MR → ℂ) :
    letI : MeasurableSpace MR := borel _
    ∫ p : ι → MR, ∏ i : ι, g i (p i) ∂(Measure.pi fun _ : ι => LocalJacquet.openCellHaar ℝ r t) =
      ∏ i : ι, ∫ x, g i x ∂(LocalJacquet.openCellHaar ℝ r t) := by
  let _ : MeasurableSpace MR := borel _
  have := sigmaFinite_openCellHaar_real r t
  exact integral_fintype_prod_eq_prod (μ := fun _ : ι => LocalJacquet.openCellHaar ℝ r t) g

/-- Fubini for a product of functions of the coordinates, complex open cells. -/
theorem integral_pi_complex (g : ι → MC → ℂ) :
    letI : MeasurableSpace MC := borel _
    ∫ p : ι → MC, ∏ i : ι, g i (p i) ∂(Measure.pi fun _ : ι => LocalJacquet.openCellHaar ℂ r t) =
      ∏ i : ι, ∫ x, g i x ∂(LocalJacquet.openCellHaar ℂ r t) := by
  let _ : MeasurableSpace MC := borel _
  have := sigmaFinite_openCellHaar_complex r t
  exact integral_fintype_prod_eq_prod (μ := fun _ : ι => LocalJacquet.openCellHaar ℂ r t) g

end Local

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- The archimedean open-cell Haar measure is a positive multiple of the product of the local
open-cell Haar measures: the integral of a product of integrable local functions of the
components is that multiple of the product of the local integrals. -/
theorem exists_integral_components :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (gR : RP → MR → ℂ) (gC : CP → MC → ℂ),
        (∀ v, letI : MeasurableSpace MR := borel _;
          Integrable (gR v) (LocalJacquet.openCellHaar ℝ r t)) →
        (∀ w, letI : MeasurableSpace MC := borel _;
          Integrable (gC w) (LocalJacquet.openCellHaar ℂ r t)) →
        (letI : MeasurableSpace EM := borel _;
          Integrable (fun X => (∏ v : RP, gR v (realMatrixComponent v X)) *
            ∏ w : CP, gC w (complexMatrixComponent w X)) (archimedeanOpenCellHaar F r t)) ∧
        (letI : MeasurableSpace EM := borel _;
          letI : MeasurableSpace MR := borel _;
          letI : MeasurableSpace MC := borel _;
          ∫ X, (∏ v : RP, gR v (realMatrixComponent v X)) *
              ∏ w : CP, gC w (complexMatrixComponent w X) ∂(archimedeanOpenCellHaar F r t) =
            (κ : ℂ) * ((∏ v : RP, ∫ x, gR v x ∂(LocalJacquet.openCellHaar ℝ r t)) *
              ∏ w : CP, ∫ y, gC w y ∂(LocalJacquet.openCellHaar ℂ r t))) := by
  let mE : MeasurableSpace EM := borel _
  let mR : MeasurableSpace MR := borel _
  let mC : MeasurableSpace MC := borel _
  have : BorelSpace EM := ⟨rfl⟩
  have : BorelSpace MR := ⟨rfl⟩
  have : BorelSpace MC := ⟨rfl⟩
  have : SecondCountableTopology (InfiniteAdeles F) := infiniteAdeles_secondCountableTopology F
  have : SecondCountableTopology EM :=
    inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
  have : SecondCountableTopology MR :=
    inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → ℝ))
  have : SecondCountableTopology MC :=
    inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → ℂ))
  have : LocallyCompactSpace EM :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → InfiniteAdeles F))
  have : LocallyCompactSpace MR :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → ℝ))
  have : LocallyCompactSpace MC :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → ℂ))
  have hμR := isAddHaarMeasure_openCellHaar_real r t
  have hμC := isAddHaarMeasure_openCellHaar_complex r t
  have : SigmaFinite (LocalJacquet.openCellHaar ℝ r t) := sigmaFinite_openCellHaar_real r t
  have : SigmaFinite (LocalJacquet.openCellHaar ℂ r t) := sigmaFinite_openCellHaar_complex r t
  have hμ : (archimedeanOpenCellHaar F r t).IsAddHaarMeasure := by
    unfold archimedeanOpenCellHaar
    infer_instance
  let e := matrixComponentsAddEquiv (F := F) r t
  let φ : EM ≃ᵐ ((RP → MR) × (CP → MC)) :=
    (Homeomorph.mk e.toEquiv (continuous_matrixComponentsAddEquiv r t)
      (continuous_matrixComponentsAddEquiv_symm r t)).toMeasurableEquiv
  have hφ : ∀ X, φ X = (fun v => realMatrixComponent v X, fun w => complexMatrixComponent w X) :=
    fun _ => rfl
  have : ∀ _ : RP, (LocalJacquet.openCellHaar ℝ r t).IsAddHaarMeasure := fun _ => hμR
  have : ∀ _ : CP, (LocalJacquet.openCellHaar ℂ r t).IsAddHaarMeasure := fun _ => hμC
  have hρR : (Measure.pi fun _ : RP => LocalJacquet.openCellHaar ℝ r t).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hρC : (Measure.pi fun _ : CP => LocalJacquet.openCellHaar ℂ r t).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hρ : ((Measure.pi fun _ : RP => LocalJacquet.openCellHaar ℝ r t).prod
      (Measure.pi fun _ : CP => LocalJacquet.openCellHaar ℂ r t)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hν : ((archimedeanOpenCellHaar F r t).map φ).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map (archimedeanOpenCellHaar F r t) e
      (continuous_matrixComponentsAddEquiv r t) (continuous_matrixComponentsAddEquiv_symm r t)
  obtain ⟨c, hc⟩ : ∃ c : NNReal, (archimedeanOpenCellHaar F r t).map φ =
      c • (Measure.pi fun _ : RP => LocalJacquet.openCellHaar ℝ r t).prod
        (Measure.pi fun _ : CP => LocalJacquet.openCellHaar ℂ r t) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hc0 : c ≠ 0 := by
    intro h0
    have hz : (archimedeanOpenCellHaar F r t).map φ = 0 := by rw [hc, h0, zero_smul]
    exact (Measure.IsAddHaarMeasure.toIsOpenPosMeasure
      (μ := (archimedeanOpenCellHaar F r t).map φ)).open_pos Set.univ isOpen_univ
      Set.univ_nonempty (by rw [hz]; rfl)
  refine ⟨(c : ℝ), lt_of_le_of_ne c.2 (fun h => hc0 (NNReal.coe_eq_zero.mp h.symm)), ?_⟩
  intro gR gC hR hC
  let H : (RP → MR) × (CP → MC) → ℂ := fun p => (∏ v : RP, gR v (p.1 v)) * ∏ w : CP, gC w (p.2 w)
  have hHρ : Integrable H ((Measure.pi fun _ : RP => LocalJacquet.openCellHaar ℝ r t).prod
      (Measure.pi fun _ : CP => LocalJacquet.openCellHaar ℂ r t)) := by
    have h3 := (integrable_pi_real r t gR hR).mul_prod (integrable_pi_complex r t gC hC)
    exact h3
  have hHν : Integrable H ((archimedeanOpenCellHaar F r t).map φ) := by
    rw [hc]
    exact hHρ.smul_measure ENNReal.coe_ne_top
  have hcomp : (fun X => (∏ v : RP, gR v (realMatrixComponent v X)) *
      ∏ w : CP, gC w (complexMatrixComponent w X)) = H ∘ φ := rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact (integrable_map_equiv φ H).mp hHν
  · have h4 : ∫ p, H p ∂((archimedeanOpenCellHaar F r t).map φ) =
        ∫ X, H (φ X) ∂(archimedeanOpenCellHaar F r t) := integral_map_equiv φ H
    have h5 : ∫ p, H p ∂((archimedeanOpenCellHaar F r t).map φ) =
        c • ∫ p, H p ∂((Measure.pi fun _ : RP => LocalJacquet.openCellHaar ℝ r t).prod
          (Measure.pi fun _ : CP => LocalJacquet.openCellHaar ℂ r t)) := by
      rw [hc]
      exact integral_smul_nnreal_measure H c
    have h6 : ∫ p, H p ∂((Measure.pi fun _ : RP => LocalJacquet.openCellHaar ℝ r t).prod
          (Measure.pi fun _ : CP => LocalJacquet.openCellHaar ℂ r t)) =
        (∫ x, (fun x : RP → MR => ∏ v : RP, gR v (x v)) x
          ∂(Measure.pi fun _ : RP => LocalJacquet.openCellHaar ℝ r t)) *
        ∫ y, (fun y : CP → MC => ∏ w : CP, gC w (y w)) y
          ∂(Measure.pi fun _ : CP => LocalJacquet.openCellHaar ℂ r t) :=
      integral_prod_mul (fun x : RP → MR => ∏ v : RP, gR v (x v))
        (fun y : CP → MC => ∏ w : CP, gC w (y w))
    have h7 := integral_pi_real r t gR
    have h8 := integral_pi_complex r t gC
    have h9 : ∫ X, (∏ v : RP, gR v (realMatrixComponent v X)) *
          ∏ w : CP, gC w (complexMatrixComponent w X) ∂(archimedeanOpenCellHaar F r t) =
        c • ((∏ v : RP, ∫ x, gR v x ∂(LocalJacquet.openCellHaar ℝ r t)) *
          ∏ w : CP, ∫ y, gC w y ∂(LocalJacquet.openCellHaar ℂ r t)) := by
      refine h4.symm.trans (h5.trans ?_)
      rw [h6]
      exact congrArg _ (congrArg₂ _ h7 h8)
    rw [h9, NNReal.smul_def, Complex.real_smul]

end Langlands.Global.CuspidalPairEisenstein.ArchimedeanJacquet
