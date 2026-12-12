import Langlands.Analysis.CompactlySupportedMulConvolution
import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Langlands.BaseChange.Unitary.SimilitudeScalarTestPushforward
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Scalar tests for a real norm and its map of tori -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Function MeasureTheory MeasureTheory.Measure NumberField _root_.Algebra
open Langlands.QuotientIntegration
open scoped CompactlySupported NNReal

scoped instance scalarFactorBorelSpace : BorelSpace ℝ≥0ˣ := by
  constructor
  change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
  rw [BorelSpace.measurable_eq (α := ℝ≥0)]
  exact borel_comap.symm.trans (congrArg (fun t => @borel ℝ≥0ˣ t)
    Units.isEmbedding_val₀.isInducing.eq_induced.symm)

scoped instance scalarFactorSecondCountable : SecondCountableTopology ℝ≥0ˣ :=
  (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).secondCountableTopology

scoped instance scalarFactorLocallyCompactSpace : LocallyCompactSpace ℝ≥0ˣ := by
  let e := Nonneg.unitsHomeomorphPos ℝ
  let : LocallyCompactSpace { r : ℝ // 0 < r } :=
    (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  exact e.isOpenEmbedding.locallyCompactSpace

/-- Multiply positive scalar coordinates along the cyclic fibres. -/
def similitudeArchScalarNormHom (I : Type) (l : ℕ) :
    SimilitudeArchScalars (I × Fin l) →ₜ* SimilitudeArchScalars I where
  toFun := similitudeArchScalarNorm l
  map_one' := funext fun v => by simp [similitudeArchScalarNorm]
  map_mul' x y := funext fun v => by
    change (∏ s : Fin l, x (v, s) * y (v, s)) = _
    exact Finset.prod_mul_distrib
  continuous_toFun := continuous_pi fun v =>
    continuous_finsetProd _ fun s _ => continuous_apply (v, s)

theorem similitudeArchScalarNormHom_surjective (I : Type) {l : ℕ} [NeZero l] :
    Surjective (similitudeArchScalarNormHom I l) := by
  classical
  intro y
  refine ⟨fun p => if p.2 = 0 then y p.1 else 1, funext fun i => ?_⟩
  change similitudeArchScalarNorm l (fun p => if p.2 = 0 then y p.1 else 1) i = y i
  simp [similitudeArchScalarNorm]

section Characters

variable {A B : Type*} [CommGroup A] [CommGroup B]
  [TopologicalSpace A] [TopologicalSpace B]

/-- A character trivial on the kernel descends through a surjective open homomorphism. -/
private theorem exists_char_of_ker_le (f : A →ₜ* B) (hf : IsOpenQuotientMap f)
    (χ : A →ₜ* Circle) (hker : f.toMonoidHom.ker ≤ χ.toMonoidHom.ker) :
    ∃ ζ : B →ₜ* Circle, χ = ζ.comp f := by
  let ζ := f.toMonoidHom.liftOfSurjective hf.surjective ⟨χ.toMonoidHom, hker⟩
  have hcomp (x : A) : ζ (f x) = χ x := by
    exact f.toMonoidHom.liftOfRightInverse_comp_apply (surjInv hf.surjective)
      (rightInverse_surjInv hf.surjective) ⟨χ.toMonoidHom, hker⟩ x
  have hζ : Continuous ζ := by
    apply hf.continuous_comp_iff.mp
    rw [show (ζ : B → Circle) ∘ f = χ from funext hcomp]
    exact χ.continuous
  exact ⟨⟨ζ, hζ⟩, ContinuousMonoidHom.ext fun x => (hcomp x).symm⟩

variable [IsTopologicalGroup A]

/-- Translation by a kernel element kills an integral with a character that does not descend. -/
private theorem integral_starCharacter_pullback_eq_zero
    [MeasurableSpace A] [BorelSpace A]
    (f : A →ₜ* B) (hf : IsOpenQuotientMap f)
    (μ : Measure A) [μ.IsMulLeftInvariant] (χ : A →ₜ* Circle)
    (hχ : ¬ ∃ ζ : B →ₜ* Circle, χ = ζ.comp f) (q : C(B, ℂ)) :
    ∫ z, star (χ z : ℂ) * q (f z) ∂μ = 0 := by
  have hker : ¬ f.toMonoidHom.ker ≤ χ.toMonoidHom.ker :=
    fun h => hχ (exists_char_of_ker_le f hf χ h)
  obtain ⟨x, hx, hxχ⟩ := Set.not_subset.mp hker
  have hfx : f x = 1 := hx
  have hxstar : star (χ x : ℂ) ≠ 1 := by
    intro he
    apply hxχ
    change χ x = 1
    apply Circle.coe_injective
    simpa using congrArg star he
  let F (z : A) := star (χ z : ℂ) * q (f z)
  have hmul : (∫ z, F (x * z) ∂μ) = star (χ x : ℂ) * ∫ z, F z ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only [F]
      simp only [map_mul, hfx, one_mul, Circle.coe_mul, star_mul, mul_left_comm, mul_assoc]
  have hzero : (star (χ x : ℂ) - 1) * (∫ z, F z ∂μ) = 0 := by
    rw [sub_mul, one_mul, ← hmul, integral_mul_left_eq_self, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hxstar)

private theorem isOpenQuotientMap_of_surj
    [IsTopologicalGroup B] [SigmaCompactSpace A] [BaireSpace B] [T2Space B]
    (f : A →ₜ* B) (hf : Surjective f) :
    IsOpenQuotientMap f :=
  ⟨hf, f.continuous, f.toMonoidHom.isOpenMap_of_sigmaCompact hf f.continuous⟩

end Characters

section ScalarTests

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "I" => NumberField.InfinitePlace k

/-- Lift the upper scalar character and take the actual real norm pushforward.
The lower torus integral is the descended character integral or zero. -/
theorem exists_similitudeScalarTestPair (a : SimilitudeGlobalArchimedeanCharts D)
    (χ : SimilitudeArchScalarTorus (I × Fin l) →ₜ* Circle) :
    ∃ (h : C_c(SimilitudeArchScalars I, ℂ)) (h' : C_c(SimilitudeArchScalars (I × Fin l), ℂ)),
      (∀ q : C(SimilitudeArchScalarTorus (I × Fin l), ℂ),
        (∫ x, h' x * q (a.extension.torus x) ∂a.extension.measureScalar) =
          ∫ z, star (χ z : ℂ) * q z ∂a.extension.measureTorus) ∧
      (∀ q : C(SimilitudeArchScalars I, ℂ),
        (∫ x, h x * q x ∂a.base.measureScalar) =
          ∫ x, h' x * q (similitudeArchScalarNorm l x) ∂a.extension.measureScalar) ∧
      (∀ ζ : SimilitudeArchScalarTorus I →ₜ* Circle, χ = ζ.comp a.torusNorm →
        ∀ q : C(SimilitudeArchScalarTorus I, ℂ),
          (∫ x, h x * q (a.base.torus x) ∂a.base.measureScalar) =
            ∫ z, star (ζ z : ℂ) * q z ∂a.base.measureTorus) ∧
      ((¬ ∃ ζ : SimilitudeArchScalarTorus I →ₜ* Circle, χ = ζ.comp a.torusNorm) →
        ∀ q : C(SimilitudeArchScalarTorus I, ℂ),
          ∫ x, h x * q (a.base.torus x) ∂a.base.measureScalar = 0) := by
  let : NeZero l := ⟨Nat.ne_of_gt D.cyclic.pos⟩
  let : a.extension.measureScalar.IsHaarMeasure := a.extension.measureScalarHaar
  let : a.extension.measureTorus.IsHaarMeasure := a.extension.measureTorusHaar
  let : a.base.measureScalar.IsHaarMeasure := a.base.measureScalarHaar
  let N := similitudeArchScalarNormHom I l
  have hN := similitudeArchScalarNormHom_surjective I (l := l)
  have hπ := isOpenQuotientMap_of_surj a.extension.torus a.extension.torusSurjective
  obtain ⟨P, hPsurj, hP⟩ := exists_haarTestPushforward a.extension.torus
    a.extension.measureScalar a.extension.measureTorus hπ.isOpenMap hπ.surjective
  let χc : C_c(SimilitudeArchScalarTorus (I × Fin l), ℂ) :=
    CompactlySupportedContinuousMap.continuousMapEquiv
      ⟨fun z => star (χ z : ℂ), continuous_star.comp (continuous_subtype_val.comp χ.continuous)⟩
  obtain ⟨h', hh'⟩ := hPsurj χc
  obtain ⟨Q, _, hQ⟩ := exists_haarTestPushforward N a.extension.measureScalar a.base.measureScalar
    (isOpenQuotientMap_of_surj N hN).isOpenMap hN
  have hupper (q : C(SimilitudeArchScalarTorus (I × Fin l), ℂ)) :
      (∫ x, h' x * q (a.extension.torus x) ∂a.extension.measureScalar) =
        ∫ z, star (χ z : ℂ) * q z ∂a.extension.measureTorus := by
    rw [← hP, hh']
    rfl
  have hlower (q : C(SimilitudeArchScalarTorus I, ℂ)) :
      (∫ x, Q h' x * q (a.base.torus x) ∂a.base.measureScalar) =
        ∫ z, star (χ z : ℂ) * q (a.torusNorm z) ∂a.extension.measureTorus := by
    calc
      _ = ∫ x, h' x * q (a.base.torus (N x)) ∂a.extension.measureScalar :=
        hQ h' (q.comp ⟨a.base.torus, a.base.torus.continuous⟩)
      _ = ∫ x, h' x * q (a.torusNorm (a.extension.torus x)) ∂a.extension.measureScalar := by
        simp only [a.torusNorm_compatible]
        rfl
      _ = _ := hupper (q.comp ⟨a.torusNorm, a.torusNorm.continuous⟩)
  refine ⟨Q h', h', hupper, hQ h', ?_, ?_⟩
  · intro ζ hζ q
    rw [hlower, hζ, ← a.torusNorm_haar]
    exact (integral_map_of_stronglyMeasurable a.torusNorm.continuous.measurable
      (((continuous_star.comp (continuous_subtype_val.comp ζ.continuous)).mul
        q.continuous).stronglyMeasurable)).symm
  · intro hχ q
    rw [hlower]
    exact integral_starCharacter_pullback_eq_zero a.torusNorm
      (isOpenQuotientMap_of_surj a.torusNorm a.torusNorm_surjective) a.extension.measureTorus χ hχ q

end ScalarTests

section Convolution

open Langlands.Analysis

variable {A C : Type*} [Group A] [Group C] [TopologicalSpace A] [TopologicalSpace C]
  [IsTopologicalGroup A] [IsTopologicalGroup C] [LocallyCompactSpace A] [LocallyCompactSpace C]
  [SecondCountableTopology A] [SecondCountableTopology C]
  [MeasurableSpace A] [MeasurableSpace C] [BorelSpace A] [BorelSpace C]
  {μ : Measure A} {ν : Measure C} [μ.IsHaarMeasure] [ν.IsHaarMeasure]

private theorem integral_selfConvolution_pushforward (π : A →ₜ* C) (h : C_c(A, ℂ))
    (g : C_c(C, ℂ))
    (hπ : ∀ q : C(C, ℂ), (∫ x, h x * q (π x) ∂μ) = ∫ y, g y * q y ∂ν)
    (q : C(C, ℂ)) :
    (∫ x, compactlySupportedMulConvolution μ h h x * q (π x) ∂μ) =
      ∫ y, compactlySupportedMulConvolution ν g g y * q y ∂ν := by
  let Q (y : C) : C(C, ℂ) := ⟨fun z => q (y * z), q.continuous.comp
    (continuous_const.mul continuous_id)⟩
  let V : C(C, ℂ) := ⟨fun y => ∫ z, g z * q (y * z) ∂ν, by
    have hc : Continuous (uncurry fun (y z : C) => g z * q (y * z)) :=
      (g.continuous.comp continuous_snd).mul (q.continuous.comp (continuous_fst.mul continuous_snd))
    have hs (y : C) : (∫ z in tsupport g, g z * q (y * z) ∂ν) =
        ∫ z, g z * q (y * z) ∂ν :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    simpa only [hs] using
      continuous_parametric_integral_of_continuous (μ := ν) hc g.hasCompactSupport⟩
  rw [integral_compactlySupportedMulConvolution_mul μ h h (w := fun x => q (π x))
      (q.continuous.comp π.continuous),
    integral_compactlySupportedMulConvolution_mul ν g g q.continuous]
  calc
    _ = ∫ y, h y * V (π y) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp only [map_mul, mul_assoc, integral_const_mul]
        exact congrArg (h y * ·) (hπ (Q (π y)))
    _ = ∫ y, g y * V y ∂ν := hπ V
    _ = _ := by simp only [V, ContinuousMap.coe_mk, mul_assoc, integral_const_mul]

private def starCharacterTest [CompactSpace C] (χ : C →ₜ* Circle) : C_c(C, ℂ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun z => star (χ z : ℂ), continuous_star.comp (continuous_subtype_val.comp χ.continuous)⟩

private theorem selfConvolution_starCharacterTest [CompactSpace C] [IsProbabilityMeasure ν]
    (χ : C →ₜ* Circle) :
    compactlySupportedMulConvolution ν (starCharacterTest χ) (starCharacterTest χ) =
      starCharacterTest χ := by
  ext x
  change (∫ y, star (χ y : ℂ) * star (χ (y⁻¹ * x) : ℂ) ∂ν) = star (χ x : ℂ)
  simp only [← star_mul', ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
  simp

/-- The lift of a conjugate character induces the same functional on the
compact group after self-convolution. -/
theorem integral_selfConvolution_character_lift
    [CompactSpace C] [IsProbabilityMeasure ν] (π : A →ₜ* C) (h : C_c(A, ℂ))
    (χ : C →ₜ* Circle)
    (hπ : ∀ q : C(C, ℂ), (∫ x, h x * q (π x) ∂μ) =
      ∫ y, star (χ y : ℂ) * q y ∂ν) (q : C(C, ℂ)) :
    (∫ x, compactlySupportedMulConvolution μ h h x * q (π x) ∂μ) =
      ∫ x, h x * q (π x) ∂μ := by
  rw [integral_selfConvolution_pushforward π h (starCharacterTest χ) hπ,
    selfConvolution_starCharacterTest, hπ]
  rfl

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "I" => NumberField.InfinitePlace k

/-- Self-convolution preserves both real norm matching and the torus projections
of the scalar lifts. The zero density on the lower torus remains zero. -/
theorem exists_similitudeScalarConvolutionPair (a : SimilitudeGlobalArchimedeanCharts D)
    (χ : SimilitudeArchScalarTorus (I × Fin l) →ₜ* Circle) :
    ∃ (h : C_c(SimilitudeArchScalars I, ℂ)) (h' : C_c(SimilitudeArchScalars (I × Fin l), ℂ)),
      let u := haveI := a.base.measureScalarHaar
        compactlySupportedMulConvolution a.base.measureScalar h h
      let u' := haveI := a.extension.measureScalarHaar
        compactlySupportedMulConvolution a.extension.measureScalar h' h'
      (∀ q : C(SimilitudeArchScalarTorus (I × Fin l), ℂ),
        (∫ x, u' x * q (a.extension.torus x) ∂a.extension.measureScalar) =
          ∫ z, star (χ z : ℂ) * q z ∂a.extension.measureTorus) ∧
      (∀ q : C(SimilitudeArchScalars I, ℂ),
        (∫ x, u x * q x ∂a.base.measureScalar) =
          ∫ x, u' x * q (similitudeArchScalarNorm l x) ∂a.extension.measureScalar) ∧
      (∀ ζ : SimilitudeArchScalarTorus I →ₜ* Circle, χ = ζ.comp a.torusNorm →
        ∀ q : C(SimilitudeArchScalarTorus I, ℂ),
          (∫ x, u x * q (a.base.torus x) ∂a.base.measureScalar) =
            ∫ z, star (ζ z : ℂ) * q z ∂a.base.measureTorus) ∧
      ((¬ ∃ ζ : SimilitudeArchScalarTorus I →ₜ* Circle, χ = ζ.comp a.torusNorm) →
        ∀ q : C(SimilitudeArchScalarTorus I, ℂ),
          ∫ x, u x * q (a.base.torus x) ∂a.base.measureScalar = 0) := by
  let := a.base.measureScalarHaar
  let := a.extension.measureScalarHaar
  let := a.base.measureTorusHaar
  let := a.extension.measureTorusHaar
  let := a.base.measureTorusProbability
  let := a.extension.measureTorusProbability
  obtain ⟨h, h', hχ, hnorm, hζ, hzero⟩ := exists_similitudeScalarTestPair D a χ
  refine ⟨h, h', ?_, ?_, ?_, ?_⟩
  · intro q
    rw [integral_selfConvolution_pushforward a.extension.torus h' (starCharacterTest χ) hχ,
      selfConvolution_starCharacterTest]
    rfl
  · intro q
    exact (integral_selfConvolution_pushforward (similitudeArchScalarNormHom I l) h' h
      (fun r => (hnorm r).symm) q).symm
  · intro ζ hχζ q
    rw [integral_selfConvolution_pushforward a.base.torus h (starCharacterTest ζ) (hζ ζ hχζ),
      selfConvolution_starCharacterTest]
    rfl
  · intro hχζ q
    have hz (q : C(SimilitudeArchScalarTorus I, ℂ)) :
        (∫ x, h x * q (a.base.torus x) ∂a.base.measureScalar) =
          ∫ y, (0 : C_c(SimilitudeArchScalarTorus I, ℂ)) y * q y ∂a.base.measureTorus := by
      simpa only [CompactlySupportedContinuousMap.zero_apply, zero_mul, integral_zero] using hzero hχζ q
    rw [integral_selfConvolution_pushforward a.base.torus h 0 hz]
    simp

end Convolution

end Langlands.BaseChange.Unitary
