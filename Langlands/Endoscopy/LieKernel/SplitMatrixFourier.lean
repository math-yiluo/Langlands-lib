import Langlands.Endoscopy.LieKernel.WeylSplit
import Langlands.Endoscopy.LieKernel.SplitMatrixCoordinates
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Self-dual measures of the trace pairing in matrix coordinates -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

variable {F : Type u} [Field F]

/-- The coordinates `((p, s), (q, r)) ↦ [[p, q], [r, s]]` of the Lie algebra. -/
def e4 : ((F × F) × (F × F)) ≃ₗ[F] Space (G2 F) := blockEquiv.symm.trans coord

theorem e4_apply (p s q r : F) : e4 ((p, s), (q, r)) = coord !![p, q; r, s] := rfl

/-- The multiplication pairing on `F`. -/
abbrev mulForm : LinearMap.BilinForm F F := LinearMap.mul F F

/-- The dot product in the four coordinates. -/
abbrev dot4 : LinearMap.BilinForm F ((F × F) × (F × F)) :=
  prodBilinForm (prodBilinForm mulForm mulForm) (prodBilinForm mulForm mulForm)

theorem mulForm_isSymm : (mulForm (F := F)).IsSymm := ⟨fun x y => mul_comm x y⟩

theorem mulForm_nondegenerate : (mulForm (F := F)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · simpa using hx 1
  · simpa using hy 1

theorem prodBilinForm_nondegenerate {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] {B₁ : LinearMap.BilinForm F V} {B₂ : LinearMap.BilinForm F W}
    (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) : (prodBilinForm B₁ B₂).Nondegenerate := by
  refine ⟨fun v hv => ?_, fun w hw => ?_⟩
  · refine Prod.ext (h₁.1 v.1 fun y => ?_) (h₂.1 v.2 fun y => ?_)
    · simpa [prodBilinForm_apply] using hv (y, 0)
    · simpa [prodBilinForm_apply] using hv (0, y)
  · refine Prod.ext (h₁.2 w.1 fun y => ?_) (h₂.2 w.2 fun y => ?_)
    · simpa [prodBilinForm_apply] using hw (y, 0)
    · simpa [prodBilinForm_apply] using hw (0, y)

/-- Swapping the off-diagonal coordinates. -/
def offSwap : ((F × F) × (F × F)) ≃ₗ[F] ((F × F) × (F × F)) :=
  (LinearEquiv.refl F (F × F)).prodCongr (LinearEquiv.prodComm F F F)

theorem offSwap_apply (p s q r : F) : offSwap ((p, s), (q, r)) = ((p, s), (r, q)) := rfl

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

attribute [local instance] locallyOfFiniteType_G2

/-- The Borel structure of the field. -/
@[instance_reducible]
def measurableSpaceF : MeasurableSpace F := borel F

theorem borelSpaceF : @BorelSpace F _ measurableSpaceF := @BorelSpace.mk F _ measurableSpaceF rfl

attribute [local instance] measurableSpaceF borelSpaceF

theorem secondCountableF : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F

attribute [local instance] secondCountableF

theorem lam_isAddHaarMeasure (ψ : UnitaryAdditiveCharacter F) :
    (pairingSelfDualMeasure ψ (mulForm (F := F))).IsAddHaarMeasure := by
  have := IsModuleTopology.isTopologicalAddGroup F F
  have := locallyCompactSpace_of_finiteDimensional F F
  have := compactOpenExhaustion_of_finiteDimensional F F
  exact isAddHaarMeasure_selfDualMeasure
    (isSelfDualBicharacter_pairingCharacter ψ mulForm_isSymm mulForm_nondegenerate)

theorem prodForm_isAddHaarMeasure (ψ : UnitaryAdditiveCharacter F) :
    (pairingSelfDualMeasure ψ (prodBilinForm (mulForm (F := F)) mulForm)).IsAddHaarMeasure := by
  have := IsModuleTopology.isTopologicalAddGroup F (F × F)
  have := locallyCompactSpace_of_finiteDimensional F (F × F)
  have := compactOpenExhaustion_of_finiteDimensional F (F × F)
  exact isAddHaarMeasure_selfDualMeasure
    (isSelfDualBicharacter_pairingCharacter ψ (WeylSplit.isSymm_prod mulForm_isSymm mulForm_isSymm)
      (prodBilinForm_nondegenerate mulForm_nondegenerate mulForm_nondegenerate))

attribute [local instance] lam_isAddHaarMeasure prodForm_isAddHaarMeasure

theorem trace_e4_offSwap {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)
    (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y))
    (x y : (F × F) × (F × F)) :
    P.pairing.form (e4 x) (e4 (offSwap y)) = dot4 x y := by
  obtain ⟨⟨p, s⟩, ⟨q, r⟩⟩ := x
  obtain ⟨⟨p', s'⟩, ⟨q', r'⟩⟩ := y
  rw [offSwap_apply, e4_apply, e4_apply, ht]
  simp [prodBilinForm_apply, Matrix.trace_fin_two]
  ring

/-- The self-dual measure of `F` for the multiplication pairing. -/
abbrev lam (ψ : UnitaryAdditiveCharacter F) : Measure F := pairingSelfDualMeasure ψ mulForm

theorem distribHaarChar_det_offSwap :
    distribHaarChar F (LinearEquiv.det (offSwap (F := F))) = 1 := by
  have h2 : (offSwap (F := F)).trans offSwap = LinearEquiv.refl F _ := by
    ext x <;> rfl
  have hd : LinearEquiv.det (offSwap (F := F)) * LinearEquiv.det (offSwap (F := F)) = 1 := by
    rw [← LinearEquiv.det_trans, h2, LinearEquiv.det_refl]
  have hc := congrArg (fun d => ((distribHaarChar F d : NNReal) : ℝ)) hd
  simp only [map_mul, map_one, NNReal.coe_mul, NNReal.coe_one] at hc
  have h0 : (0 : ℝ) ≤ (distribHaarChar F (LinearEquiv.det (offSwap (F := F))) : ℝ) :=
    NNReal.coe_nonneg _
  have : ((distribHaarChar F (LinearEquiv.det (offSwap (F := F))) : NNReal) : ℝ) = 1 := by
    nlinarith
  exact_mod_cast this

/-- The self-dual measure of the trace pairing in matrix coordinates. -/
theorem dx_eq_map {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)
    (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y)) :
    P.dx = (((lam ψ).prod (lam ψ)).prod ((lam ψ).prod (lam ψ))).map e4 := by
  have hs1 := mulForm_isSymm (F := F)
  have hn1 := mulForm_nondegenerate (F := F)
  have hs2 := WeylSplit.isSymm_prod hs1 hs1
  have hn2 := prodBilinForm_nondegenerate hn1 hn1
  have hs4 : (dot4 (F := F)).IsSymm := WeylSplit.isSymm_prod hs2 hs2
  have hn4 : (dot4 (F := F)).Nondegenerate := prodBilinForm_nondegenerate hn2 hn2
  have h1 := map_selfDualMeasure_pairing_of_modulus_eq_one ψ dot4 P.pairing.form hs4
    P.pairing.symmetric hn4 P.pairing.nonsingular e4 offSwap (trace_e4_offSwap P ht)
    distribHaarChar_det_offSwap
  change pairingSelfDualMeasure ψ P.pairing.form = _
  rw [← h1]
  congr 1
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let : MeasurableSpace (F × F)ˣ := borel _
  have : BorelSpace (F × F)ˣ := ⟨rfl⟩
  let : MeasurableSpace ((F × F) × (F × F))ˣ := borel _
  have : BorelSpace ((F × F) × (F × F))ˣ := ⟨rfl⟩
  have hF := ((selfDualPi.{u, u, u, u} F).2 F F).1 ψ mulForm mulForm hs1 hs1 hn1 hn1
  have hFF := ((selfDualPi.{u, u, u, u} F).2 (F × F) (F × F)).1 ψ _ _ hs2 hs2 hn2 hn2
  rw [hFF, hF]

theorem isModuleTopology_space : IsModuleTopology F (Space (G2 F)) := ⟨rfl⟩

attribute [local instance] isModuleTopology_space

/-- The coordinate homeomorphism. -/
def e4Homeo : ((F × F) × (F × F)) ≃ₜ Space (G2 F) where
  toEquiv := e4.toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap e4.toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap e4.symm.toLinearMap

/-- The coordinates `(((p, s), q), r) ↦ [[p, q], [r, s]]` as a measurable equivalence. -/
def e4m : (((F × F) × F) × F) ≃ᵐ Space (G2 F) :=
  MeasurableEquiv.prodAssoc.trans e4Homeo.toMeasurableEquiv

theorem e4m_apply (p s q r : F) : e4m (((p, s), q), r) = coord !![p, q; r, s] := rfl

/-- The self-dual measure of the trace pairing in the ordered coordinates. -/
theorem dx_eq_map' {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)
    (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y)) :
    P.dx = ((((lam ψ).prod (lam ψ)).prod (lam ψ)).prod (lam ψ)).map e4m := by
  rw [dx_eq_map P ht, ← Measure.prodAssoc_prod,
    Measure.map_map (show Measurable (⇑(e4 (F := F))) from e4Homeo.continuous.measurable)
      MeasurableEquiv.prodAssoc.measurable]
  rfl

/-- Integration against the self-dual measure in coordinates. -/
theorem integral_dx {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)
    (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y))
    (h : Space (G2 F) → ℂ) :
    ∫ y, h y ∂P.dx = ∫ t, h (e4m t) ∂((((lam ψ).prod (lam ψ)).prod (lam ψ)).prod (lam ψ)) := by
  rw [dx_eq_map' P ht, integral_map_equiv]

/-- Scaling of the self-dual measure of `F`. -/
theorem integral_comp_mul_left (ψ : UnitaryAdditiveCharacter F) (h : F → ℂ) {c : F} (hc : c ≠ 0) :
    ∫ u, h (c * u) ∂(lam ψ) =
      ((LocalField.residueNormalizedAbsoluteValue F c)⁻¹ : ℝ) * ∫ v, h v ∂(lam ψ) := by
  let T : F ≃ₗ[F] F := LinearEquiv.smulOfUnit (Units.mk0 c hc)
  have hT : (lam ψ).map T = (distribHaarChar F (LinearEquiv.det T))⁻¹ • lam ψ :=
    map_linearEquiv_addHaar (lam ψ) T
  have hdet : LinearEquiv.det T = Units.mk0 c hc := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    have : (T : F →ₗ[F] F) = c • LinearMap.id := by
      ext
      change (Units.mk0 c hc : Fˣ) • (1 : F) = c • (1 : F)
      rw [Units.smul_def, Units.val_mk0]
    rw [this, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
      Units.val_mk0]
  let Th : F ≃ₜ F :=
    { toEquiv := T.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap T.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap T.symm.toLinearMap }
  have h1 : ∫ u, h (c * u) ∂(lam ψ) = ∫ v, h v ∂((lam ψ).map T) := by
    exact (integral_map_equiv Th.toMeasurableEquiv h).symm
  rw [h1, hT, integral_smul_nnreal_measure, hdet, NNReal.smul_def, NNReal.coe_inv,
    HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue, Units.val_mk0,
    Complex.real_smul]

/-- The multiplication bicharacter. -/
abbrev mulChar (ψ : UnitaryAdditiveCharacter F) : F → F → ℂ := pairingCharacter ψ mulForm

theorem mulChar_selfDual (ψ : UnitaryAdditiveCharacter F) : IsSelfDualBicharacter (mulChar ψ) :=
  isSelfDualBicharacter_pairingCharacter ψ mulForm_isSymm mulForm_nondegenerate

theorem mulChar_apply (ψ : UnitaryAdditiveCharacter F) (x y : F) :
    mulChar ψ x y = ψ.complex (x * y) := rfl

/-- Fourier inversion on `F` at the origin. -/
theorem integral_fourier_eq (ψ : UnitaryAdditiveCharacter F) (g : SchwartzBruhat F) :
    ∫ v, (∫ r, ψ.complex (v * r) * g.val r ∂lam ψ) ∂lam ψ = g.val 0 := by
  have := IsModuleTopology.isTopologicalAddGroup F F
  have := locallyCompactSpace_of_finiteDimensional F F
  have := compactOpenExhaustion_of_finiteDimensional F F
  have h := bicharacterFourier_bicharacterFourier_selfDualMeasure (mulChar_selfDual ψ) g.2 0
  rw [neg_zero] at h
  rw [← h, bicharacterFourier_apply]
  change _ = ∫ v, mulChar ψ 0 v * bicharacterFourier (lam ψ) (mulChar ψ) g.val v ∂lam ψ
  congr 1
  funext v
  rw [mulChar_apply, zero_mul, AddChar.map_zero_eq_one, one_mul, bicharacterFourier_apply]
  rfl

/-- The character is locally constant. -/
theorem isLocallyConstant_complex (ψ : UnitaryAdditiveCharacter F) :
    IsLocallyConstant (fun x : F => ψ.complex x) := by
  have h := (mulChar_selfDual ψ).isLocallyConstant
  have : (fun x : F => ψ.complex x) = (fun p : F × F => mulChar ψ p.1 p.2) ∘ (fun x => (1, x)) := by
    funext x
    simp [mulChar_apply]
  rw [this]
  exact h.comp_continuous (continuous_const.prodMk continuous_id)

theorem t2Space_F : T2Space F := LocalFieldTopology.t2Space F

attribute [local instance] t2Space_F

/-- The ordered coordinates as a homeomorphism. -/
def e4mHomeo : (((F × F) × F) × F) ≃ₜ Space (G2 F) :=
  (Homeomorph.prodAssoc (F × F) F F).trans e4Homeo

theorem e4mHomeo_apply (z : ((F × F) × F) × F) : e4mHomeo z = e4m z := rfl

theorem continuous_e4m : Continuous (e4m (F := F)) := by
  have : (e4m (F := F) : _ → _) = e4mHomeo := funext fun z => rfl
  rw [this]
  exact e4mHomeo.continuous

/-- The test function `(r, t) ↦ ψ(a p + b s) h(e4m(t, r))`. -/
def lineTest (ψ : UnitaryAdditiveCharacter F) (a b : F) (h : SchwartzBruhat (Space (G2 F))) :
    SchwartzBruhat (F × ((F × F) × F)) :=
  ⟨fun z => ψ.complex (a * z.2.1.1 + b * z.2.1.2) * h.val (e4m (z.2, z.1)), by
    refine ⟨?_, ?_⟩
    · refine IsLocallyConstant.mul ?_ ?_
      · exact (isLocallyConstant_complex ψ).comp_continuous
          ((continuous_const.mul (continuous_fst.comp (continuous_fst.comp continuous_snd))).add
            (continuous_const.mul (continuous_snd.comp (continuous_fst.comp continuous_snd))))
      · exact h.2.1.comp_continuous (continuous_e4m.comp (continuous_snd.prodMk continuous_fst))
    · refine HasCompactSupport.mul_left ?_
      have : (fun z : F × ((F × F) × F) => h.val (e4m (z.2, z.1))) =
          h.val ∘ ((Homeomorph.prodComm F ((F × F) × F)).trans e4mHomeo) := funext fun z => rfl
      rw [this]
      exact h.2.2.comp_homeomorph _⟩

theorem lineTest_apply (ψ : UnitaryAdditiveCharacter F) (a b : F)
    (h : SchwartzBruhat (Space (G2 F))) (z : F × ((F × F) × F)) :
    (lineTest ψ a b h).val z = ψ.complex (a * z.2.1.1 + b * z.2.1.2) * h.val (e4m (z.2, z.1)) :=
  rfl

/-- Integrating a Fourier transform along the upper unipotent line gives the constant
term of the test function along the upper triangular matrices. -/
theorem integral_hat_line [CharZero F] {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)
    (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y))
    (h : SchwartzBruhat (Space (G2 F))) (a b : F) :
    ∫ v, (P.hat h).val (coord !![a, v; 0, b]) ∂lam ψ =
      ∫ t : (F × F) × F, ψ.complex (a * t.1.1 + b * t.1.2) *
        h.val (coord !![t.1.1, t.2; 0, t.1.2]) ∂(((lam ψ).prod (lam ψ)).prod (lam ψ)) := by
  let H := lineTest ψ a b h
  let Gf := SchwartzBruhat.partialIntegral H (((lam ψ).prod (lam ψ)).prod (lam ψ))
  have key : ∀ v, (P.hat h).val (coord !![a, v; 0, b]) =
      ∫ r, ψ.complex (v * r) * Gf.val r ∂lam ψ := by
    intro v
    rw [(fourier.2 (G2 F) ψ P).2.1 h, integral_dx P ht]
    have hint : ∀ z : ((F × F) × F) × F,
        ψ.complex (P.pairing.form (e4m z) (coord !![a, v; 0, b])) * h.val (e4m z) =
          ψ.complex (v * z.2) * H.val (z.2, z.1) := by
      rintro ⟨⟨⟨p, s⟩, q⟩, r⟩
      rw [e4m_apply, ht, lineTest_apply]
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.head_cons]
      have e1 : p * a + q * 0 + (r * v + s * b) = (a * p + b * s) + v * r := by ring
      rw [e1, AddChar.map_add_eq_mul]
      change _ = _ * (_ * h.val (e4m (((p, s), q), r)))
      rw [e4m_apply]
      ring
    have hcont : Continuous (fun z : ((F × F) × F) × F => ψ.complex (v * z.2) * H.val (z.2, z.1)) :=
      (ψ.continuous_complex.comp (continuous_const.mul continuous_snd)).mul
        (H.2.1.continuous.comp (continuous_snd.prodMk continuous_fst))
    have hsupp : HasCompactSupport
        (fun z : ((F × F) × F) × F => ψ.complex (v * z.2) * H.val (z.2, z.1)) := by
      refine HasCompactSupport.mul_left ?_
      have : (fun z : ((F × F) × F) × F => H.val (z.2, z.1)) =
          H.val ∘ (Homeomorph.prodComm ((F × F) × F) F) := funext fun z => rfl
      rw [this]
      exact H.2.2.comp_homeomorph _
    rw [integral_congr_ae (Filter.Eventually.of_forall hint),
      integral_prod_symm _ (hcont.integrable_of_hasCompactSupport hsupp)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only
    rw [integral_const_mul]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_fourier_eq ψ Gf]
  rfl

end Local

end Langlands.Endoscopy.LieKernel.SplitMatrix
