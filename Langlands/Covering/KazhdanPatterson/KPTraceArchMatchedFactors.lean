import Langlands.Covering.KazhdanPatterson.KPTraceArchPowerCentre
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages

/-! # Matching the centrally averaged factors at all infinite places -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open KTheory NumberField Global Filter IsDedekindDomain TraceFormula
open GlobalClassFieldTheory.Reciprocity Automorphic AdelicBlockDeterminantCharacter
open KPArchRadial KPArchRadial.ComplexPlace
open GeneralLinear (scalar scalarCenterContinuousEquiv)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator CompactlySupported NNReal
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "I" => NumberField.InfinitePlace K
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "L" => fun i => GeneralLinear (r+1) (F i)
local notation "G" => GeneralLinear (r+1) ℂ
local notation "D" => C.datum
local notation "E" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "ξ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
local notation "η" => kpTraceCoverRestriction D
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

section Place
variable (v : NumberField.InfinitePlace K)
local notation "w" => (Sum.inr v : V)
local notation "hv" => IsTotallyComplex.isComplex v
local notation "S" => (D).localCocycle w
local notation "Q" => WeilHilbertSymbol.kpNumberFieldLocalBruhatCocycle hζ c C.hc C.ρ w
local notation "e" => WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv hζ c C.hc C.ρ C.hJ C.s C.hs w

open WeilHilbertSymbol in
/-- The normalized adelic scalar agrees with the power in the split coordinates. -/
theorem archCentrePower_embedding (a : (F w)ˣ) :
    (D).localEmbedding w (C.archCentrePower v a).val = kpScalarPowerAtPlace hζ c C.hc C.ρ C.hJ C.s C.hs w a := by
  change _ = (D).localEmbedding w ((e).symm (scalarPowerLift Q n a))
  apply congrArg ((D).localEmbedding w)
  rw [scalarPowerLift_eq_corrected_pow _ _ _
    (kpNumberFieldLocalBruhatCocycle_diagonal hζ c C.hc C.ρ C.hcoeff w)]
  have he : WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a a = 1 := by
    simp [WeilHilbertSymbol.kpNumberFieldPlacePairing_of_isComplex hζ hv]
  rw [he, map_one, one_pow, inv_one, map_one, one_mul, map_pow]
  let y := (e).symm (sectionMap Q (scalar a))
  have hy : y.right = scalar a := by
    rw [← kpNumberFieldLocalBruhatEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs w y]
    unfold y
    rw [MulEquiv.apply_symm_apply]
    rfl
  apply (splitEquiv hv C).injective
  change splitEquiv hv C ((splitEquiv hv C).symm (1,scalar (a ^ n))) = splitEquiv hv C (y ^ n)
  rw [MulEquiv.apply_symm_apply,map_pow (splitEquiv hv C)]
  apply Prod.ext
  · exact Subtype.ext (splitEquiv hv C y).1.property.symm
  · change scalar (a ^ n) = y.right ^ n
    rw [hy,map_pow]

open private continuous_linear continuous_cover from Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedAverages

/-- The place conditions for the scalar comparison follow from the global
conditions, with the positive split factor acting trivially. -/
theorem archCentre_characters (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) :
    letI := C.topology
    letI := (D).adelicTopology
    Compat χ Ω → (∀ a : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K a) = 1) →
    Continuous ((ξ) χ w) ∧ Continuous (η Ω w) ∧
    (∀ a, η Ω w ⟨inl S a, (S).inl_mem_center a⟩ = C.ε.val a) ∧
    ∀ a, η Ω w (C.archCentrePower v a) = (ξ) χ w (scalarCenterContinuousEquiv (Nat.succ_pos r) a) := by
  let := C.topology
  let := (D).adelicTopology
  intro hc hχ
  refine ⟨continuous_linear χ w,continuous_cover C hc.2.1 w,?_,?_⟩
  · intro a
    refine Eq.trans ?_ (hc.2.2.2.1 a)
    exact congrArg Ω (Subtype.ext ((D).localEmbedding_inl w a))
  intro a
  obtain ⟨hz,hz'⟩ := hc.2.2.2.2.2 w a
  rw [← linear_tensor_restriction n χ hχ]
  refine (congrArg Ω (Subtype.ext (C.archCentrePower_embedding v a))).trans (hz'.trans ?_)
  exact (kpTrace_linear_restriction n (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom hχ w a).symm
end Place

/-- Multiply just the infinite covering factors by their measure corrections. -/
def archScale (b : I → ℝ≥0) (u : ∀ i : V, (E) i → ℂ) : ∀ i : V, (E) i → ℂ
  | .inl v => u (.inl v)
  | .inr v => (b v : ℂ) • u (.inr v)

omit [IsTotallyComplex K] in
theorem archScale_input (b : I → ℝ≥0) (u : ∀ i : V, (E) i → ℂ) (v : I) : letI := C.topology
    kpTraceInputAt D C.ε.val (.inr v) (u (.inr v)) →
      kpTraceInputAt D C.ε.val (.inr v) (C.archScale b u (.inr v)) := by
  let := C.topology
  rintro ⟨hs,hc,hk,ha⟩
  refine ⟨?_,continuous_const.smul hc,hk.comp_left (mul_zero (b v : ℂ)),?_⟩
  · intro g
    obtain ⟨h,hh,hg⟩ := hs g
    refine ⟨(b v : ℂ) • h, (ArchimedeanGL.smoothFunctions K (r+1)).smul_mem _ hh,?_⟩
    filter_upwards [hg] with y hy x hx
    exact congrArg ((b v : ℂ) * ·) (hy x hx)
  · intro a x
    simp only [archScale, Pi.smul_apply, smul_eq_mul, ha, mul_left_comm]

omit [IsTotallyComplex K] in
theorem archScale_convolution (b : I → ℝ≥0) (hb : ∀ v, 0 < b v) (u : ∀ i : V, (E) i → ℂ)
    [∀ i : V, MeasurableSpace ((E) i)] (μ₀ : ∀ i : V, Measure ((E) i)) : letI := C.topology
    kpTraceArchConvolution D μ₀ C.ε.val u → kpTraceArchConvolution D μ₀ C.ε.val (C.archScale b u) := by
  let := C.topology
  intro h v
  obtain ⟨p,q,hp,hq,z,hz,he⟩ := h v
  have h₀ : (b v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (hb v).ne')
  refine ⟨p,q,hp,hq,z / (b v : ℂ),div_ne_zero hz h₀, fun y => ?_⟩
  rw [he,archScale,Pi.smul_apply,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ h₀]

/-- The same positive factors work for every compatible pair of characters
trivial on the linear split factor and every radial family of successor index. -/
def ArchMatchedFactorsStatement : Prop :=
  ∀ [∀ i : V, MeasurableSpace (Subgroup.center ((L) i))] [∀ i : V, MeasurableSpace (Subgroup.center ((E) i))]
    [∀ i : V, BorelSpace (Subgroup.center ((L) i))]
    (m : ∀ i : V, Measure (Subgroup.center ((L) i))) (p : ∀ i : V, Measure (Subgroup.center ((E) i)))
    [∀ i, IsHaarMeasure (m i)], letI := C.topology
    letI := (D).adelicTopology
    ∀ [∀ i : V, BorelSpace (Subgroup.center ((E) i))] [∀ i, IsHaarMeasure (p i)],
    ∃ b : I → ℝ≥0, (∀ v, 0 < b v) ∧
    ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
    (∀ a : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K a) = 1) →
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] (R : I → ℝ) (j : ℕ)
      (f : ∀ i : V, (L) i → ℂ) (u : ∀ i : V, (E) i → ℂ), HasArchPowerFactors C μ R (j+1) f u →
      let t := C.archScale b u
      (∀ v : I, C.LocalTest (.inr v) (f (.inr v)) (t (.inr v))) ∧
      kpTraceInfiniteMatch C (fun i => centerAverage (m i) ((ξ) χ i) (f i))
        (fun i => centerAverage (p i) (η Ω i) (t i)) ∧
      kpTraceLinearArchSmooth f ∧ (∀ v : I, kpTraceInputAt D C.ε.val (.inr v) (t (.inr v))) ∧
      ∀ [∀ i : V, MeasurableSpace ((E) i)] [∀ i : V, BorelSpace ((E) i)]
        (μ₀ : ∀ i : V, Measure ((E) i)) [∀ i, IsHaarMeasure (μ₀ i)], kpTraceArchConvolution D μ₀ C.ε.val t

theorem archMatchedFactors : C.ArchMatchedFactorsStatement := by
  let := C.topology
  let := (D).adelicTopology
  intro _ _ _ m p _ _ _
  choose b hb h using fun v : I => C.archPowerCentre v (m (.inr v)) (p (.inr v))
  refine ⟨b,hb,?_⟩
  intro χ Ω hc hχ _ _ μ _ R j f u hfu t
  have ht (v : I) : kpTraceInputAt D C.ε.val (.inr v) (t (.inr v)) :=
    C.archScale_input b u v (hfu.input v)
  refine ⟨fun v => ⟨(hfu.localTest v).1,(hfu.localTest v).2.1,(ht v).2⟩,?_,hfu.linearSmooth,ht,?_⟩
  · apply kpTraceInfiniteMatch.of_trivial_sign C _ _ (Or.inr inferInstance)
    intro x hx v
    obtain ⟨hξ,hη,hε,ha⟩ := C.archCentre_characters v χ Ω hc hχ
    dsimp only [t,archScale]
    rw [hfu.1 v,hfu.2 v]
    exact h v _ _ hξ hη hε ha μ (R v) (j+1) x hx.isRegularSemisimple
  · intro _ _ μ₀ _
    exact C.archScale_convolution b hb u μ₀ (hfu.convolution μ₀)

end Langlands.KazhdanPatterson.KPTraceCoverData
