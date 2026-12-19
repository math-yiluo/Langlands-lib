import Langlands.Covering.KazhdanPatterson.KPTraceComplexCoverPowers
import Langlands.Covering.KazhdanPatterson.KPTraceComplexLinearPowers
import Langlands.Covering.KazhdanPatterson.KPTraceArchPowersStatement
import Langlands.Covering.KazhdanPatterson.KPFixedCentreArchAverage
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCentre
import Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch

/-! # Matched convolution powers over totally complex number fields -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global KTheory NumberField IsDedekindDomain
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic TraceFormula ArchimedeanGL
open AdelicBlockDeterminantCharacter kpTraceCentreCoordinates KPArchRadial KPArchRadial.ComplexPlace
open scoped Classical NNReal Matrix.Norms.Operator RestrictedProduct
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open private exists_central_rescaling from Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)

/-- Change the normalization of each covering test, independently of the power index. -/
def rescaleCoverTest (d : V → ℝ≥0) (u : ∀ w : V, (B) w → ℂ) : ∀ w : V, (B) w → ℂ :=
  fun w => (d w : ℂ) • u w

variable {C}

theorem LocalTest.rescaleCover {w : V} {f : (L) w → ℂ} {u : ∀ i : V, (B) i → ℂ}
    (h : C.LocalTest w f (u w)) (d : V → ℝ≥0) :
    C.LocalTest w f (C.rescaleCoverTest d u w) := by
  let := C.topology
  obtain ⟨hc,hs,hc',hs',hε⟩ := h
  refine ⟨hc,hs,continuous_const.mul hc',hs'.mul_left,fun a x => ?_⟩
  change (d w : ℂ) * u w _ = _ * ((d w : ℂ) * u w x)
  rw [hε,mul_left_comm]

theorem rescaleCoverTest_convolution [∀ w : V, MeasurableSpace ((B) w)]
    {m : ∀ w : V, Measure ((B) w)} {u : ∀ w : V, (B) w → ℂ}
    (d : V → ℝ≥0) (hd : ∀ w, 0 < d w) :
    letI := C.topology
    kpTraceArchConvolution D m C.ε.val u → kpTraceArchConvolution D m C.ε.val (C.rescaleCoverTest d u) := by
  let := C.topology
  intro h v
  obtain ⟨f,g,hf,hg,a,ha,he⟩ := h v
  have hn : (d (.inr v) : ℂ) ≠ 0 := by exact_mod_cast (hd (.inr v)).ne'
  refine ⟨f,g,hf,hg,a / (d (.inr v) : ℂ),div_ne_zero ha hn,fun y => ?_⟩
  rw [he,rescaleCoverTest,Pi.smul_apply,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hn]

/-- Identify the local characters in the power problem with those used in the
central averaging formula. -/
theorem PlaceCharacters.restrictions {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.PlaceCharacters χ Ω ξ η)
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1) :
    ξ = (χ') χ ∧ η = kpTraceCoverRestriction D Ω := by
  constructor
  · funext w
    apply MonoidHom.ext
    intro z
    obtain ⟨a,rfl⟩ := (scalarCenterContinuousEquiv (Nat.succ_pos r)).surjective z
    rw [h.1]
    symm
    refine Eq.trans ?_ (kpTrace_linear_restriction 1 (Nat.succ_pos r)
      (centralIdeleCharacter K χ).toMonoidHom hχ w a)
    apply congrArg ((ω) χ)
    apply Subtype.ext
    apply congrArg (kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r))
    let insert := fun (d : DecidableEq V) =>
      letI := d
      RestrictedProduct.mulSingle J w (scalar a)
    exact congrArg insert (Subsingleton.elim (inferInstance : DecidableEq V) (Classical.typeDecidableEq V))
  · funext w
    apply MonoidHom.ext
    intro z
    rw [h.2]
    apply congrArg Ω
    exact Subtype.ext (RestrictedProductCocycleData.kpTrace_single_val D w z)

variable (C) [CompactSpace (AdeleQuotient K)] [IsTotallyComplex K]

/-- The archimedean power assertion for totally complex fields, with arbitrary
prescribed Haar measures on the two families of centres. -/
theorem exists_complexMatchedPowers (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val) :
  letI := C.topology
  letI := C.group
  ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    S.val.HasCentralCharacter χ →
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
  ∀ (ξ : ∀ w, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w, Subgroup.center (B w) →* ℂˣ),
    C.PlaceCharacters χ Ω ξ η →
  ∀ [∀ w, MeasurableSpace (Subgroup.center ((L) w))] [∀ w, BorelSpace (Subgroup.center ((L) w))]
    [∀ w, MeasurableSpace (Subgroup.center (B w))] [∀ w, BorelSpace (Subgroup.center (B w))]
    (m : ∀ w, Measure (Subgroup.center ((L) w))) (p : ∀ w, Measure (Subgroup.center (B w)))
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    [Fintype ↥(kpArchimedeanPlaces K)] [∀ w, MeasurableSpace (B w)] [∀ w, BorelSpace (B w)]
    [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val)]
    [BorelSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val)],
  ∃ (μ : ∀ w, Measure (B w)) (β : Measure (∀ i : ↥(kpArchimedeanPlaces K), B i.val))
    (g : ℕ → SmoothCompactKernel K (r+1)) (f : ℕ → ∀ w, (L) w → ℂ) (U : ℕ → ∀ w, B w → ℂ) (a b : ℝ),
    (∀ w, (μ w).IsHaarMeasure) ∧ β.IsHaarMeasure ∧ C.MatchedPowers S β m p ξ η μ g f U a b := by
  let := C.topology
  have := C.group
  intro χ Ω hχ hΩ ξ η hplace _ _ _ _ m p _ _ _ _ _ _ _
  have hpos := centralIdeleCharacter_positive_of_splitCentre hχ S.property
  obtain ⟨rfl,rfl⟩ := hplace.restrictions hpos
  obtain ⟨_,_,_,ht,ht',hl,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  obtain ⟨q,hq,hpair,_⟩ := exists_archCentreMeasures C m p
  choose d hd he using fun w => exists_central_rescaling (p w) (q w)
  let : MeasurableSpace (GeneralLinear (r+1) ℂ) := borel _
  let : BorelSpace (GeneralLinear (r+1) ℂ) := ⟨rfl⟩
  let ν : Measure (GeneralLinear (r+1) ℂ) := haar
  have : ν.IsHaarMeasure := by unfold ν; infer_instance
  obtain ⟨R,hr⟩ := exists_detecting_radialSquares ν n S hs
  obtain ⟨a,ha⟩ := hr.linearPowers
  choose f u hu using fun j => HasArchPowerFactors.extend C ν R j (fun _ _ => 0) (fun _ _ => 0)
  let U := fun j => C.rescaleCoverTest d (u j)
  obtain ⟨β,b,hβ,hb⟩ := C.complexCoverPowers ν U R (fun v => d (.inr v))
    (fun v => hd (.inr v)) (by
      intro j v x
      unfold U rescaleCoverTest
      rw [(hu j).1.2 v,Pi.smul_apply,smul_eq_mul])
  let μ : ∀ w : V, Measure (B w) := fun _ => haar
  have hμ : ∀ w, (μ w).IsHaarMeasure := fun _ => by unfold μ; infer_instance
  refine ⟨μ,β,archLinearKernel ν n R,f,U,a,b,hμ,hβ,ha,hb,?_⟩
  intro k
  let j := 2*k+1
  have hj := (hu j).1
  refine ⟨fun v => (hj.localTest v).rescaleCover d,?_,hj.linearSmooth,
    rescaleCoverTest_convolution d hd (hj.convolution μ),hj.realizesKernel⟩
  have heq : (fun w => centerAverage (p w) (kpTraceCoverRestriction D Ω w) (U j w)) =
      kpTensorCentralAverages q (kpTraceCoverRestriction D Ω) (u j) := funext fun w => he w _ _
  change kpTraceInfiniteMatch C _ (fun w => centerAverage (p w) (kpTraceCoverRestriction D Ω w) (U j w))
  rw [heq]
  exact hj.averagedMatch hpair hpos hΩ

end KPTraceCoverData
end Langlands.KazhdanPatterson
