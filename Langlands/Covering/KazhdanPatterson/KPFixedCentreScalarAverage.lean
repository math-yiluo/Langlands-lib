import Langlands.Covering.KazhdanPatterson.KPFixedCentreScalarTransfer

/-! # Central averaging for scalar orbital transfer -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6144
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.GeneralLinear
open _root_.MeasureTheory _root_.MeasureTheory.Measure _root_.Topology
open scoped Classical Matrix.Norms.Operator Pointwise
open private power_orbit from Langlands.Covering.KazhdanPatterson.KPStarOrbitalAverage
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [NormedField F] [ProperSpace F] {r n : ℕ}
local notation "G" => Langlands.GeneralLinear r F
local notation "Q" => (fun x : G => LeftQuotient (glCentralizer x))

/-- Compact support jointly in the conjugating coset and the central scalar. -/
def HasCompactScalarOrbitSupport (x : G) (f : G → ℂ) : Prop :=
  HasCompactSupport (f ∘ kpTraceLocalScalarOrbit x)

/-- Positive powers on the units of a proper normed field are proper. -/
theorem proper_units_pow (hn : 0 < n) : IsProperMap (fun a : Fˣ => a ^ n) := by
  have hp : IsProperMap (fun a : F => a ^ n) := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨continuous_pow _, ?_⟩
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_pow_cobounded_cobounded hn.ne'
  let j (a : Fˣ) : F × F := (a, ↑a⁻¹)
  have hj : IsProperMap j :=
    ((Homeomorph.refl F).prodCongr MulOpposite.opHomeomorph.symm).isProperMap.comp
      Units.isClosedEmbedding_embedProduct.isProperMap
  refine isProperMap_of_comp_of_t2 (continuous_pow n) hj.continuous ?_
  convert (hp.prodMap hp).comp hj using 1
  funext a
  change ((↑(a ^ n) : F), (↑((a ^ n)⁻¹) : F)) = ((a : F) ^ n, (↑a⁻¹ : F) ^ n)
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

private theorem compact_bound (hr : 0 < r) {U V : Set G} (hU : IsCompact U) (hV : IsCompact V) :
    IsCompact (kpTraceScalarBound U V) := by
  have hc : Continuous (determinant (n := r) (R := F)) := determinantContinuous.continuous
  apply (proper_units_pow hr).isCompact_preimage
  change IsCompact (Set.image2 (fun a b : Fˣ => a / b) (determinant '' V) (determinant '' U))
  rw [← Set.image_prod]
  exact ((hV.image hc).prod (hU.image hc)).image (continuous_fst.div' continuous_snd)

variable [LocallyCompactSpace (Langlands.GeneralLinear r F)] [SigmaCompactSpace (Langlands.GeneralLinear r F)]

/-- Over a proper normed field, the determinant bounds the scalar, leaving a
closed regular orbit in a compact set. -/
theorem proper_scalar_orbit (hr : 0 < r) {x : G} (hx : IsRegularSemisimple x) :
    IsProperMap (kpTraceLocalScalarOrbit x) := by
  let j : Q x → G := twistedOrbitFunction (MonoidHom.id G) x id
  have hj : IsClosedEmbedding j :=
    (isClosed_regularSemisimpleOrbit x hx).isClosedEmbedding_subtypeVal.comp
      (regularSemisimpleOrbitHomeomorph x hx).isClosedEmbedding
  have hs : Continuous (scalar (n := r) (R := F)) := GeneralLinear.scalarContinuous.continuous
  have hc : Continuous (kpTraceLocalScalarOrbit x) :=
    (hs.comp continuous_snd).mul (hj.continuous.comp continuous_fst)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun {V} hV => ?_⟩
  let B := kpTraceScalarBound {x} V
  have hb : IsCompact B := compact_bound hr isCompact_singleton hV
  let t (p : Fˣ × G) := (scalar p.1 : G)⁻¹ * p.2
  have ht : Continuous t := (hs.comp continuous_fst).inv.mul continuous_snd
  refine ((hj.isCompact_preimage ((hb.prod hV).image ht)).prod hb).of_isClosed_subset
    (hV.isClosed.preimage hc) ?_
  rintro ⟨q,a⟩ ha
  induction q using Quotient.inductionOn with
  | h g =>
    change scalar a * (g⁻¹ * x * g) ∈ V at ha
    have hB : a ∈ B := kpTraceScalarBound_mem (Set.mem_singleton x) g ha
    refine ⟨⟨(a, scalar a * (g⁻¹ * x * g)), ⟨hB, ha⟩, ?_⟩, hB⟩
    exact inv_mul_cancel_left _ _

/-- The same properness holds after a positive power with regular value. -/
theorem proper_scalar_orbit_pow (hr : 0 < r) (hn : 0 < n) {x : G} (hx : IsRegularSemisimple (x ^ n)) :
    IsProperMap (fun t => kpTraceLocalScalarOrbit x t ^ n) := by
  have h (T : Subgroup G) (e : glCentralizer (x ^ n) = T) :
      IsProperMap (fun t : LeftQuotient T × Fˣ => scalar (t.2 ^ n) *
        ((Quotient.out t.1)⁻¹ * x ^ n * Quotient.out t.1)) := by
    subst T
    convert (proper_scalar_orbit hr hx).comp
      (isProperMap_id.prodMap (proper_units_pow (F := F) hn)) using 1
    funext t
    exact congrArg (fun g => scalar (t.2 ^ n) * twistedOrbitFunction (MonoidHom.id G) (x ^ n) id g)
      (Quotient.out_eq t.1)
  convert h _ (glCentralizer_pow_of_regular hx) using 1
  funext t
  exact power_orbit t.1 t.2

theorem HasCompactScalarOrbitSupport.of_compact (hr : 0 < r) {x : G}
    (hx : IsRegularSemisimple x) {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactScalarOrbitSupport x f := by
  have : T2Space (Q x) := (regularSemisimpleOrbitHomeomorph x hx).symm.t2Space
  refine HasCompactSupport.of_support_subset_isCompact
    ((proper_scalar_orbit hr hx).isCompact_preimage hf) ?_
  exact fun t ht => subset_tsupport f ht

theorem HasCompactScalarOrbitSupport.of_power (hr : 0 < r) (hn : 0 < n) {x : G}
    (hx : IsRegularSemisimple (x ^ n)) {f : G → ℂ} (hf : HasCompactSupport f) :
    HasCompactScalarOrbitSupport x (fun g => f (g ^ n)) := by
  have : T2Space (Q x) := (regularSemisimpleOrbitHomeomorph x (kpRegular_of_regular_pow hx)).symm.t2Space
  refine HasCompactSupport.of_support_subset_isCompact
    ((proper_scalar_orbit_pow hr hn hx).isCompact_preimage hf) ?_
  exact fun t ht => subset_tsupport f ht

variable [SecondCountableTopology (Langlands.GeneralLinear r F)] [MeasurableSpace Fˣ] [BorelSpace Fˣ]

/-- Exchange regular orbital integration and central averaging on a jointly
compact support. -/
theorem HasCompactScalarOrbitSupport.swap_average (hr : 0 < r) {x : G}
    (hx : IsRegularSemisimple x) (ν : Measure (Q x)) [IsFiniteMeasureOnCompacts ν]
    (μ : Measure Fˣ) [IsFiniteMeasureOnCompacts μ] (ω : Fˣ →* ℂˣ) (hω : Continuous ω)
    {f : G → ℂ} (hf : Continuous f) (hs : HasCompactScalarOrbitSupport x f) :
    orbitalIntegral x ν (glCentralAverage μ ω f) =
      ∫ a, orbitalIntegral x ν (fun g => f (scalar a * g)) * (ω a : ℂ) ∂μ := by
  have : LocallyCompactSpace Fˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : SecondCountableTopology Fˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have := leftQuotient_secondCountableTopology (glCentralizer x)
  have := leftQuotient_locallyCompactSpace (glCentralizer x)
  have : T2Space (Q x) := (regularSemisimpleOrbitHomeomorph x hx).symm.t2Space
  let I (q : Q x) (a : Fˣ) := f (kpTraceLocalScalarOrbit x (q,a)) * (ω a : ℂ)
  have hc := hf.comp (proper_scalar_orbit hr hx).continuous
  have hi : Continuous (Function.uncurry I) :=
    hc.mul (Units.continuous_val.comp (hω.comp continuous_snd))
  have hk : HasCompactSupport (Function.uncurry I) :=
    HasCompactSupport.mul_right (f' := fun p : Q x × Fˣ => (ω p.2 : ℂ)) hs
  have he := integral_integral_swap (μ := ν) (ν := μ) (f := I)
    (hi.integrable_of_hasCompactSupport hk)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h g => rfl
  · apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    unfold I
    rw [integral_mul_const]
    congr 1
    apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    induction q using Quotient.inductionOn with
    | h g => rfl

/-- Any common continuous central character preserves the weighted orbital
identity after averaging with the same scalar measure. -/
theorem HasScalarOrbitalTransfer.average {x : G} {d d' : ℂ} {f g : G → ℂ}
    (h : HasScalarOrbitalTransfer x d d' f g) (hr : 0 < r) (hx : IsRegularSemisimple x)
    (hf : Continuous f) (hs : HasCompactScalarOrbitSupport x f)
    (hg : Continuous g) (ht : HasCompactScalarOrbitSupport x g)
    (μ : Measure Fˣ) [IsFiniteMeasureOnCompacts μ] (ω : Fˣ →* ℂˣ) (hω : Continuous ω)
    (ν : Measure (Q x)) [hν : ν.Regular] (hi : ∀ y, MeasurePreserving (rightTranslate _ y) ν ν) :
    d * orbitalIntegral x ν (glCentralAverage μ ω f) =
      d' * orbitalIntegral x ν (glCentralAverage μ ω g) := by
  rw [hs.swap_average hr hx ν μ ω hω hf, ht.swap_average hr hx ν μ ω hω hg,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [← mul_assoc, h a ν hν hi, mul_assoc]

end Langlands.KazhdanPatterson.KPArchRadial
