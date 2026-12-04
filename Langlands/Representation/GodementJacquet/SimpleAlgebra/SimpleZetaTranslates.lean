import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.HarmonicAnalysis.CompactCosetExpansion
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaFourier
import Langlands.Representation.GodementJacquet.SimpleAlgebra.SimpleZetaUnitHaar

/-! # Two-sided compact translates of reduced-trace Fourier tests -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory Set Filter _root_.Topology
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.CentralSimple
open Langlands.Automorphic.DivisionHeckeClass
open scoped ENNReal NNReal

universe u

section Translates

variable {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]

/-- The two-sided Schwartz–Bruhat translate `x ↦ Φ (a * x * b)`. -/
def simpleZetaTranslate (Φ : SchwartzBruhat B) (a b : Bˣ) : SchwartzBruhat B :=
  Φ.compLeftInverse (fun x => a.val * x * b.val) (fun x => (a⁻¹).val * x * (b⁻¹).val)
    ((continuous_const.mul continuous_id).mul continuous_const)
    ((continuous_const.mul continuous_id).mul continuous_const)
    (fun x => by simp [mul_assoc])

@[simp] theorem simpleZetaTranslate_apply (Φ : SchwartzBruhat B) (a b : Bˣ) (x : B) :
    simpleZetaTranslate Φ a b x = Φ (a.val * x * b.val) := rfl

omit [T2Space B] in
private theorem eventually_translate_on_support (Φ : SchwartzBruhat B) :
    ∀ᶠ g in 𝓝 ((1, 1) : Bˣ × Bˣ),
      ∀ x ∈ tsupport (Φ : B → ℂ), Φ (g.1.val * x * g.2.val) = Φ x := by
  apply Φ.hasCompactSupport.isCompact.eventually_forall_of_forall_eventually
  intro x _
  have hact : Continuous fun p : (Bˣ × Bˣ) × B => p.1.1.val * p.2 * p.1.2.val :=
    ((Units.continuous_val.comp (continuous_fst.comp continuous_fst)).mul
      continuous_snd).mul (Units.continuous_val.comp (continuous_snd.comp continuous_fst))
  have ha := hact.tendsto (((1, 1) : Bˣ × Bˣ), x)
  simp only [Units.val_one, one_mul, mul_one] at ha
  filter_upwards [ha.eventually (Φ.locallyConstant.eventually_eq x),
    (continuous_snd.tendsto (((1, 1) : Bˣ × Bˣ), x)).eventually
      (Φ.locallyConstant.eventually_eq x)] with p hp hq
  exact hp.trans hq.symm

omit [T2Space B] in
private theorem eventually_simpleZetaTranslate_eq (Φ : SchwartzBruhat B) :
    ∀ᶠ g in 𝓝 ((1, 1) : Bˣ × Bˣ), ∀ x, Φ (g.1.val * x * g.2.val) = Φ x := by
  have h := ((continuous_inv.comp continuous_fst).prodMk (continuous_inv.comp continuous_snd)).tendsto
    ((1, 1) : Bˣ × Bˣ)
  have h' : Tendsto (fun g : Bˣ × Bˣ => (g.1⁻¹, g.2⁻¹)) (𝓝 (1, 1)) (𝓝 (1, 1)) := by
    simpa using h
  filter_upwards [eventually_translate_on_support Φ,
    h'.eventually (eventually_translate_on_support Φ)] with g hg hi
  intro x
  by_cases hx : x ∈ tsupport (Φ : B → ℂ)
  · exact hg x hx
  by_cases hy : g.1.val * x * g.2.val ∈ tsupport (Φ : B → ℂ)
  · have hxy := hi _ hy
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one] using hxy.symm
  · rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hx]

/-- Two-sided translates along continuous maps are locally constant as a family of functions. -/
theorem isLocallyConstant_simpleZetaTranslate {X : Type*} [TopologicalSpace X]
    (Φ : SchwartzBruhat B) (a b : X → Bˣ) (ha : Continuous a) (hb : Continuous b) :
    IsLocallyConstant fun p x => simpleZetaTranslate Φ (a p) (b p) x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  have H := ((ha.mul (continuous_const (y := (a p)⁻¹))).prodMk
    ((continuous_const (y := (b p)⁻¹)).mul hb)).tendsto p
  have H' : Tendsto (fun q => (a q * (a p)⁻¹, (b p)⁻¹ * b q)) (𝓝 p) (𝓝 (1, 1)) := by
    simpa using H
  filter_upwards [H'.eventually (eventually_simpleZetaTranslate_eq Φ)] with q hq
  funext x
  have h := hq ((a p).val * x * (b p).val)
  simpa only [simpleZetaTranslate_apply, Units.val_mul, mul_assoc,
    Units.inv_mul_cancel_left, Units.mul_inv_cancel_left] using h

/-- A compact family of two-sided translates has a finite sampled Schwartz expansion. -/
theorem exists_simpleZetaTranslate_expansion {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Φ : SchwartzBruhat B) (a b : X → Bˣ) (ha : Continuous a) (hb : Continuous b) :
    ∃ (L : ℕ) (χ : Fin L → SchwartzBruhat X) (p₀ : Fin L → X),
      ∀ p x, simpleZetaTranslate Φ (a p) (b p) x =
        ∑ l, χ l p * simpleZetaTranslate Φ (a (p₀ l)) (b (p₀ l)) x := by
  obtain ⟨L, χ, p₀, h⟩ := exists_finite_schwartz_expansion _
    (isLocallyConstant_simpleZetaTranslate Φ a b ha hb) (isClosed_tsupport _).isCompact
  exact ⟨L, χ, p₀, fun p x => h x p⟩

end Translates

section Haar

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
  [TopologicalSpace B] [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]

private theorem haar_of_invariant_posCompact (μ : Measure B) [μ.IsAddHaarMeasure]
    (T : B ≃ₗ[F] B) {C : Set B} (hC : IsCompact C) (hCo : IsOpen C) (hCn : C.Nonempty)
    (hT : T ⁻¹' C = C) : distribHaarChar F T.det = 1 ∧ MeasurePreserving T μ μ := by
  let : T2Space B := t2Space_of_finiteDimensional F B
  have hm : Measurable T := (continuous_of_linearMap' T.toLinearMap).measurable
  have h := map_linearEquiv_addHaar μ T
  have hC0 := (hCo.measure_pos μ hCn).ne'
  have hCt := hC.measure_ne_top (μ := μ)
  have h' := congrArg (fun m : Measure B => m C) h
  change (μ.map T) C = ((distribHaarChar F T.det)⁻¹ • μ) C at h'
  rw [Measure.map_apply hm hCo.measurableSet, hT, Measure.smul_apply] at h'
  change μ C = (((distribHaarChar F T.det)⁻¹ : ℝ≥0) : ℝ≥0∞) * μ C at h'
  have hc : ((distribHaarChar F T.det)⁻¹ : ℝ≥0) = 1 := by
    apply ENNReal.coe_injective
    apply (ENNReal.mul_left_inj hC0 hCt).mp
    simpa only [ENNReal.coe_one, one_mul] using h'.symm
  have hc' : distribHaarChar F T.det = 1 := inv_eq_one.mp hc
  exact ⟨hc', hm, by simpa only [hc, one_smul] using h⟩

private theorem compactUnitTranslations (μ : Measure B) [μ.IsAddHaarMeasure]
    (K : OpenSubgroup Bˣ) (hK : IsCompact (K : Set Bˣ)) (k : K) :
    (distribHaarChar F (k.val.mulLeftLinearEquiv F B).det = 1 ∧
      MeasurePreserving (k.val.mulLeftLinearEquiv F B) μ μ) ∧
    MeasurePreserving (k.val.mulRightLinearEquiv F) μ μ := by
  let C := Units.val '' (K : Set Bˣ)
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  have hC : IsCompact C := hK.image Units.continuous_val
  have hCo : IsOpen C := hval.isOpenMap _ K.isOpen
  have hCn : C.Nonempty := ⟨1, 1, K.one_mem, rfl⟩
  constructor
  · apply haar_of_invariant_posCompact F μ _ hC hCo hCn
    ext x
    change k.val.val * x ∈ C ↔ x ∈ C
    constructor
    · rintro ⟨g, hg, heq⟩
      exact ⟨k.val⁻¹ * g, K.mul_mem (K.inv_mem k.property) hg, by rw [Units.val_mul, heq]; simp⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨k.val * g, K.mul_mem k.property hg, rfl⟩
  · apply (haar_of_invariant_posCompact F μ (k.val.mulRightLinearEquiv F) hC hCo hCn ?_).2
    ext x
    change x * k.val.val ∈ C ↔ x ∈ C
    constructor
    · rintro ⟨g, hg, heq⟩
      exact ⟨g * k.val⁻¹, K.mul_mem hg (K.inv_mem k.property), by
        rw [Units.val_mul, heq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g * k.val, K.mul_mem hg k.property, rfl⟩

variable [Algebra.IsCentral F B] [IsSimpleRing B]

/-- The absolute reduced norm is trivial on a compact open subgroup of the unit group. -/
theorem reducedNormAbs_compactUnit (μ : Measure B) [μ.IsAddHaarMeasure]
    (K : OpenSubgroup Bˣ) (hK : IsCompact (K : Set Bˣ)) (k : K) :
    reducedNormAbs (F := F) k.val = 1 := by
  let n := reducedDegree F B
  let t := reducedNormAbs (F := F) k.val
  have ht : 0 < t := reducedNormAbs_pos _
  have H := congrArg (fun a : ℝ≥0 => (a : ℝ)) (compactUnitTranslations F μ K hK k).1.1
  rw [Langlands.HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F, NNReal.coe_one, LinearEquiv.coe_det,
    Units.toLinearMap_mulLeftLinearEquiv, det_mulLeft_eq_reducedNormOf_pow, map_pow] at H
  change t ^ n = 1 at H
  have h := Real.pow_rpow_inv_natCast ht.le (reducedDegree_pos F B).ne'
  rw [H, Real.one_rpow] at h
  exact h.symm

omit [Algebra.IsCentral F B] in
/-- For compact open unit factors the reduced-trace Fourier transform reverses and inverts
both factors of a two-sided translate. -/
theorem simpleFourierSB_translate [CharZero F] (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure B) (K : OpenSubgroup Bˣ) (hK : IsCompact (K : Set Bˣ))
    (Φ : SchwartzBruhat B) (a b : K) :
    letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    letI : T2Space B := t2Space_of_finiteDimensional F B
    simpleFourierSB ψ μ (simpleZetaTranslate Φ a.val b.val) =
      simpleZetaTranslate (simpleFourierSB ψ μ Φ) (b⁻¹).val (a⁻¹).val := by
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let : T2Space B := t2Space_of_finiteDimensional F B
  ext y
  let T := ((a⁻¹).val.mulLeftLinearEquiv F B).trans ((b⁻¹).val.mulRightLinearEquiv F)
  let E := (linearEquivToContinuousAddEquiv T).toHomeomorph.toMeasurableEquiv
  have hP : MeasurePreserving E μ.measure μ.measure :=
    (compactUnitTranslations F μ.measure K hK b⁻¹).2.comp
      (compactUnitTranslations F μ.measure K hK a⁻¹).1.2
  simp only [simpleZetaTranslate_apply, simpleFourierSB_apply, simpleFourier]
  rw [← hP.integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  change Φ (a.val.val * ((a⁻¹).val.val * x * (b⁻¹).val.val) * b.val.val) * _ = _
  have hx : a.val.val * ((a⁻¹).val.val * x * (b⁻¹).val.val) * b.val.val = x := by
    change (a.val : B) * (((a.val⁻¹ : Bˣ) : B) * x * ((b.val⁻¹ : Bˣ) : B)) * (b.val : B) = x
    simp [mul_assoc]
  rw [hx]
  congr 2
  have ht := (isInvariantPairing_simpleTraceForm F B).isSymm.eq
    (y * (a⁻¹).val.val * x) (b⁻¹).val.val
  change reducedTraceOf (reducedDegree F B) (y * ((a⁻¹).val.val * x * (b⁻¹).val.val)) = _
  simpa only [simpleTraceForm_apply, mul_assoc] using ht

end Haar

end Langlands.GodementJacquet.SimpleAlgebra
