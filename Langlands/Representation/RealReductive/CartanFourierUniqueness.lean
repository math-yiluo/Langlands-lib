import Langlands.Representation.RealReductive.CartanFourierUniquenessStatement
import Langlands.HarmonicAnalysis.CompactCharacterCompleteness
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Fourier uniqueness on a compact group times a vector group -/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Real FourierTransform RealInnerProductSpace ComplexConjugate

universe u v

namespace Langlands.RealReductive

open HarmonicAnalysis.CompactCharacterCompleteness

private theorem separatesPoints {C : Type v} [Group C] [TopologicalSpace C]
    (hsep : ∀ c : C, c ≠ 1 → ∃ χ : PontryaginDual C, χ c ≠ 1) :
    ∀ x y : C, x ≠ y → ∃ χ : PontryaginDual C, χ x ≠ χ y := by
  intro x y hxy
  obtain ⟨χ, hχ⟩ := hsep (x * y⁻¹) (fun h => hxy (mul_inv_eq_one.mp h))
  refine ⟨χ, fun h => hχ ?_⟩
  rw [map_mul, map_inv, h, mul_inv_cancel]

/-- Integration on a compact space is bounded for the supremum norm. -/
private def compactIntegral {C : Type v} [TopologicalSpace C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] (ν : Measure C) [IsFiniteMeasure ν] :
    C(C, ℂ) →L[ℂ] ℂ := by
  have hint (f : C(C, ℂ)) : Integrable f ν :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let I : C(C, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ c, f c ∂ν
      map_add' := fun f g => integral_add (hint f) (hint g)
      map_smul' := fun a f => integral_smul a (fun c => f c) }
  exact I.mkContinuous (ν.real Set.univ) fun f =>
    (norm_integral_le_of_norm_le_const (ae_of_all _ f.norm_coe_le_norm)).trans_eq (mul_comm _ _)

/-- A continuous function on the compact factor vanishes when all its character pairings do. -/
private theorem compact_unique {C : Type v} [Group C] [TopologicalSpace C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] (ν : Measure C) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (hsep : ∀ x y : C, x ≠ y → ∃ χ : PontryaginDual C, χ x ≠ χ y) (f : C(C, ℂ))
    (hzero : ∀ χ : PontryaginDual C, (∫ c, f c * (((χ c)⁻¹ : Circle) : ℂ) ∂ν) = 0) :
    f = 0 := by
  let pairing := (compactIntegral ν).comp (ContinuousLinearMap.mul ℂ C(C, ℂ) f)
  let H : Subgroup (PontryaginDual C) := ⊤
  let S := Submodule.span ℂ (Set.range (fun χ : H => complexMap (χ : PontryaginDual C)))
  have hspan : S ≤ LinearMap.ker (pairing : C(C, ℂ) →ₗ[ℂ] ℂ) := by
    change Submodule.span ℂ _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨χ, rfl⟩
    change (∫ c, f c * ((χ : PontryaginDual C) c : ℂ) ∂ν) = 0
    have hz := hzero (χ : PontryaginDual C)⁻¹
    change (∫ c, f c * (↑((((χ : PontryaginDual C) c)⁻¹)⁻¹ : Circle) : ℂ) ∂ν) = 0 at hz
    simpa only [inv_inv] using hz
  have hdense : S.topologicalClosure = ⊤ :=
    span_topologicalClosure_eq_top H fun x y hxy => by
      obtain ⟨χ, hχ⟩ := hsep x y hxy
      exact ⟨⟨χ, Subgroup.mem_top _⟩, hχ⟩
  have hker := Submodule.topologicalClosure_minimal S hspan pairing.isClosed_ker
  rw [hdense] at hker
  have henergy : (∫ c, Complex.normSq (f c) ∂ν) = 0 := by
    have hz : pairing (star f) = 0 := hker Submodule.mem_top
    change (∫ c, f c * conj (f c) ∂ν) = 0 at hz
    simp_rw [mul_comm (f _), ← Complex.normSq_eq_conj_mul_self, integral_complex_ofReal,
      Complex.ofReal_eq_zero] at hz
    exact hz
  ext c
  change f c = 0
  by_contra hc
  have hcont : Continuous fun x => Complex.normSq (f x) :=
    Complex.continuous_normSq.comp f.continuous
  have hpos := integral_pos_of_integrable_nonneg_nonzero (μ := ν) hcont
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => Complex.normSq_nonneg (f x)) (x := c) (by simpa using hc)
  exact hpos.ne' henergy

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unitary character with the Euclidean Fourier frequency `w`. -/
private def vectorCharacter (w : E) : PontryaginDual (Multiplicative E) where
  toFun x := 𝐞 ⟪x.toAdd, w⟫
  map_one' := by change 𝐞 ⟪(0 : E), w⟫ = 1; simp
  map_mul' x y := by
    change 𝐞 ⟪x.toAdd + y.toAdd, w⟫ = 𝐞 ⟪x.toAdd, w⟫ * 𝐞 ⟪y.toAdd, w⟫
    rw [inner_add_left, AddChar.map_add_eq_mul]
  continuous_toFun := Real.continuous_fourierChar.comp
    (show Continuous (fun x : E => ⟪x, w⟫) from continuous_id.inner continuous_const)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fubini identifies the mixed coefficients with Euclidean Fourier transforms of the slices. -/
private theorem product_unique {C : Type v} [Group C] [TopologicalSpace C] [CompactSpace C]
    [MeasurableSpace C] [BorelSpace C] (ν : Measure C) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
    (hsep : ∀ x y : C, x ≠ y → ∃ χ : PontryaginDual C, χ x ≠ χ y)
    {f : C × E → ℂ} (hf : Continuous f) (hint : Integrable f (ν.prod volume))
    (hcoeff : ∀ (χ : PontryaginDual C) (w : E),
      (∫ p, (f p * (((χ p.1)⁻¹ : Circle) : ℂ)) * (𝐞 (-⟪p.2, w⟫) : ℂ) ∂(ν.prod volume)) = 0) :
    f = 0 := by
  have hslices (χ : PontryaginDual C) (x : E) :
      (∫ c, f (c, x) * (((χ c)⁻¹ : Circle) : ℂ) ∂ν) = 0 := by
    let H : C × E → ℂ := fun p => f p * complexMap χ⁻¹ p.1
    have hH : Continuous H := hf.mul ((complexMap χ⁻¹).continuous.comp continuous_fst)
    have hHint : Integrable H (ν.prod volume) :=
      hint.mul_bdd (c := 1) ((complexMap χ⁻¹).continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p => by simp)
    let G : E → ℂ := fun x => ∫ c, H (c, x) ∂ν
    let slices : C(E, C(C, ℂ)) :=
      (⟨fun p : E × C => H p.swap, hH.comp continuous_swap⟩ : C(E × C, ℂ)).curry
    have hG : Continuous G := (compactIntegral ν).continuous.comp slices.continuous
    have hGint : Integrable G := hHint.integral_prod_right
    have hFourier : 𝓕 G = 0 := by
      funext w
      let K : E → ℂ := fun t => (𝐞 (-⟪t, w⟫) : ℂ)
      have hK : Continuous K := continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp ((continuous_id.inner continuous_const).neg))
      have hHK : Integrable (fun p => H p * K p.2) (ν.prod volume) :=
        hHint.mul_bdd (c := 1) (hK.comp continuous_snd).aestronglyMeasurable
          (ae_of_all _ fun p => by simp [K])
      have hz := hcoeff χ w
      change (∫ p, H p * K p.2 ∂(ν.prod volume)) = 0 at hz
      rw [integral_prod_symm _ hHK] at hz
      simpa only [Real.fourier_eq, Pi.zero_apply, Circle.smul_def, smul_eq_mul, G, K,
        integral_mul_const, mul_comm] using hz
    have hGzero : G = 0 := by
      have hInv := hG.fourierInv_fourier_eq hGint (hFourier.symm ▸ integrable_zero _ _ _)
      rw [← hInv, hFourier]
      funext w
      simp only [Real.fourierInv_eq, Pi.zero_apply, smul_zero, integral_zero]
    exact congrFun hGzero x
  funext p
  let slice : C(C, ℂ) := ⟨fun c => f (c, p.2), hf.comp (continuous_id.prodMk continuous_const)⟩
  exact congrArg (fun q : C(C, ℂ) => q p.1) (compact_unique ν hsep slice fun χ => hslices χ p.2)

end Vector

local instance multiplicativeMeasurableSpace (G : Type*) [MeasurableSpace G] :
    MeasurableSpace (Multiplicative G) :=
  ‹MeasurableSpace G›

local instance multiplicativeBorelSpace (G : Type*) [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] : BorelSpace (Multiplicative G) :=
  ‹BorelSpace G›

private theorem multiplicative_isHaarMeasure {G : Type*} [AddGroup G] [TopologicalSpace G]
    [MeasurableSpace G] (ν : Measure G) [ν.IsAddHaarMeasure] :
    Measure.IsHaarMeasure (G := Multiplicative G) ν where
  toIsFiniteMeasureOnCompacts := ‹ν.IsAddHaarMeasure›.toIsFiniteMeasureOnCompacts
  map_mul_left_eq_self x := map_add_left_eq_self ν x.toAdd
  toIsOpenPosMeasure := ‹ν.IsAddHaarMeasure›.toIsOpenPosMeasure

private def euclideanCoordinates (C : Type v) [CommGroup C] [TopologicalSpace C] (k : ℕ) :
    C × Multiplicative (Fin k → ℝ) ≃ₜ* C × Multiplicative (EuclideanSpace ℝ (Fin k)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  let eMul : Multiplicative (Fin k → ℝ) ≃* Multiplicative (EuclideanSpace ℝ (Fin k)) :=
    AddEquiv.toMultiplicative e.toAddEquiv
  let eTop : Multiplicative (Fin k → ℝ) ≃ₜ Multiplicative (EuclideanSpace ℝ (Fin k)) := e.toHomeomorph
  exact
    { toMulEquiv := (MulEquiv.refl C).prodCongr eMul
      continuous_toFun := (Homeomorph.prodCongr (Homeomorph.refl C) eTop).continuous
      continuous_invFun := (Homeomorph.prodCongr (Homeomorph.refl C) eTop).symm.continuous }

set_option maxHeartbeats 500000 in
/-- Continuous integrable functions on the Cartan product are determined by their characters. -/
theorem cartanFourierUniqueness : CartanFourierUniquenessStatement.{u, v} := by
  intro L _ _ _ _ _ C _ _ _ _ _ k e hsep μ _ F hF hint hcoeff
  have hpair := separatesPoints hsep
  let : T2Space C := T2Space.of_injective_continuous
    (f := fun c (χ : PontryaginDual C) => χ c)
    (fun x y h => by
      by_contra hxy
      obtain ⟨χ, hχ⟩ := hpair x y hxy
      exact hχ (congrFun h χ))
    (continuous_pi fun χ => χ.continuous)
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  let E := EuclideanSpace ℝ (Fin k)
  let νE : Measure (Multiplicative E) := (volume : Measure E)
  let : νE.IsHaarMeasure := multiplicative_isHaarMeasure (volume : Measure E)
  let νC : Measure C := Measure.haar
  let P : Measure (C × Multiplicative E) := νC.prod νE
  let d : L ≃ₜ* C × Multiplicative E := e.trans (euclideanCoordinates C k)
  let dMeas := d.toHomeomorph.toMeasurableEquiv
  let μ' := μ.map dMeas
  let : μ'.IsHaarMeasure := d.isHaarMeasure_map μ
  let a := μ'.haarScalarFactor P
  have ha : a ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μ' P).ne'
  have hscale : μ' = (a : ℝ≥0∞) • P := Measure.isMulLeftInvariant_eq_smul μ' P
  let f : C × Multiplicative E → ℂ := F ∘ d.symm
  have hf : Continuous f := hF.comp d.symm.continuous
  have hfint : Integrable f μ' := by
    apply (integrable_map_equiv (μ := μ) dMeas f).mpr
    change Integrable (fun x => F (d.symm (d x))) μ
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hint
  have hPint : Integrable f P := by
    rw [hscale] at hfint
    exact (integrable_smul_measure (by simpa using ha) ENNReal.coe_ne_top).mp hfint
  have hPcoeff (η : PontryaginDual (C × Multiplicative E)) :
      (∫ p, f p * (((η p)⁻¹ : Circle) : ℂ) ∂P) = 0 := by
    have hz : (∫ p, f p * (((η p)⁻¹ : Circle) : ℂ) ∂μ') = 0 := by
      calc
        _ = ∫ x, f (d x) * (((η (d x))⁻¹ : Circle) : ℂ) ∂μ :=
          integral_map_equiv (μ := μ) dMeas (fun p => f p * (((η p)⁻¹ : Circle) : ℂ))
        _ = 0 := by
          change (∫ x, F (d.symm (d x)) * (((η (d x))⁻¹ : Circle) : ℂ) ∂μ) = 0
          have h := hcoeff (η.comp (ContinuousMonoidHom.toContinuousMonoidHom d))
          change (∫ x, F x * (((η (d x))⁻¹ : Circle) : ℂ) ∂μ) = 0 at h
          simpa only [ContinuousMulEquiv.symm_apply_apply] using h
    rw [hscale, integral_smul_measure, ENNReal.coe_toReal, smul_eq_zero] at hz
    exact hz.resolve_left (by exact_mod_cast ha)
  have fzero : f = 0 := product_unique (E := E) νC hpair hf hPint fun χ w => by
    have hprod (p : C × Multiplicative E) :
        (↑(((χ.coprod (vectorCharacter w)) p)⁻¹ : Circle) : ℂ) =
          (↑((χ p.1)⁻¹ : Circle) : ℂ) * (𝐞 (-⟪p.2.toAdd, w⟫) : ℂ) := by
      change (↑((χ p.1 * 𝐞 ⟪p.2.toAdd, w⟫)⁻¹ : Circle) : ℂ) = _
      rw [mul_inv, Circle.coe_mul, AddChar.map_neg_eq_inv]
    change (∫ p : C × Multiplicative E,
      (f p * (↑((χ p.1)⁻¹ : Circle) : ℂ)) * (𝐞 (-⟪p.2.toAdd, w⟫) : ℂ) ∂P) = 0
    calc
      _ = ∫ p, f p * (↑(((χ.coprod (vectorCharacter w)) p)⁻¹ : Circle) : ℂ) ∂P :=
        integral_congr_ae (ae_of_all _ fun p =>
          (mul_assoc _ _ _).trans (congrArg (fun z : ℂ => f p * z) (hprod p).symm))
      _ = 0 := hPcoeff (χ.coprod (vectorCharacter w))
  funext x
  change F x = 0
  have h := congrFun fzero (d x)
  change F (d.symm (d x)) = 0 at h
  simpa only [ContinuousMulEquiv.symm_apply_apply] using h

end Langlands.RealReductive
