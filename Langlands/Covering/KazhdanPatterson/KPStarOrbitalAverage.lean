import Langlands.Covering.KazhdanPatterson.KPTraceNonEllipticAverage
import Langlands.Covering.KazhdanPatterson.KPRegularStarContinuity

/-! # Scalar averaging on regular star orbits -/

noncomputable section
namespace Langlands.KazhdanPatterson

open _root_.Topology MeasureTheory QuotientIntegration BaseChange JacquetLanglands Filter
open TraceFormula (orbitalIntegral twistedOrbitFunction leftQuotient_secondCountableTopology)
open GeneralLinear (scalar scalarToCenter)
open NormalizedTwoCocycle.Extension (projection sectionMap)
open private orbital_out from Langlands.Covering.KazhdanPatterson.KPTraceSingularPower
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "Q" => (fun x : G => LeftQuotient (glCentralizer x))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private theorem power_orbit {x : G} (q : Q x) (a : Fˣ) :
    kpTraceLocalScalarOrbit x (q,a) ^ n = scalar (a ^ n) *
      ((Quotient.out q)⁻¹ * x ^ n * Quotient.out q) := by
  have he : twistedOrbitFunction (MonoidHom.id G) x id q = (Quotient.out q)⁻¹ * x * Quotient.out q :=
    congrArg (twistedOrbitFunction (MonoidHom.id G) x id) (Quotient.out_eq q).symm
  unfold kpTraceLocalScalarOrbit
  rw [he, (show Commute (scalar a) ((Quotient.out q)⁻¹ * x * Quotient.out q) from
    Matrix.GeneralLinearGroup.scalar_commute _ _).mul_pow, map_pow]
  congr 1
  simpa only [inv_inv] using (conj_pow (a := (Quotient.out q)⁻¹) (b := x) (i := n))

private theorem regular_orbit {x : G} (hx : IsRegularSemisimple (x ^ n)) (q : Q x) (a : Fˣ) :
    IsRegularSemisimple (kpTraceLocalScalarOrbit x (q,a) ^ n) := by
  rw [power_orbit]
  exact isRegularSemisimple_scalar_mul (isRegularSemisimple_conj hx _) _

private theorem proper_orbit (hr : 0 < r) (hn : 0 < n) {x : G} (hx : IsRegularSemisimple (x ^ n)) :
    IsProperMap (fun t => kpTraceLocalScalarOrbit x t ^ n) := by
  have h (T : Subgroup G) (e : glCentralizer (x ^ n) = T) :
      IsProperMap (fun t : LeftQuotient T × Fˣ => scalar (t.2 ^ n) *
        ((Quotient.out t.1)⁻¹ * x ^ n * Quotient.out t.1)) := by
    subst T
    convert (kpTraceLocalScalarOrbit_proper hr hx).comp
      (isProperMap_id.prodMap (kpTrace_isProperMap_pow (F := F) hn)) using 1
    funext t
    exact congrArg (fun g => scalar (t.2 ^ n) * twistedOrbitFunction (MonoidHom.id G) (x ^ n) id g)
      (Quotient.out_eq t.1)
  convert h _ (glCentralizer_pow_of_regular hx) using 1
  funext t
  exact power_orbit t.1 t.2

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

private theorem swap_average (hr : 0 < r) (hn : 0 < n) {x : G} (hx : IsRegularSemisimple (x ^ n))
    (ν : Measure (Q x)) [IsFiniteMeasureOnCompacts ν]
    (μ : Measure Fˣ) [IsFiniteMeasureOnCompacts μ] (ω : Fˣ →* ℂˣ) (hω : Continuous ω)
    {f : G → ℂ} (hf : ∀ y, IsRegularSemisimple (y ^ n) → ContinuousAt f y)
    {B : Set G} (hb : IsCompact B) (hs : ∀ y, f y ≠ 0 → y ^ n ∈ B) :
    orbitalIntegral x ν (glCentralAverage μ ω f) =
      ∫ a, orbitalIntegral x ν (fun g => f (scalar a * g)) * (ω a : ℂ) ∂μ := by
  have hx' := kpRegular_of_regular_pow hx
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := LocalFieldTopology.units_locallyCompactSpace F
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := leftQuotient_secondCountableTopology (glCentralizer x)
  have := leftQuotient_locallyCompactSpace (glCentralizer x)
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F r
  have : T2Space (Q x) := (regularSemisimpleOrbitHomeomorph x hx').symm.t2Space
  have hp := kpTraceLocalScalarOrbit_proper hr hx'
  let I (q : Q x) (a : Fˣ) := f (kpTraceLocalScalarOrbit x (q,a)) * (ω a : ℂ)
  have hc : Continuous (f ∘ kpTraceLocalScalarOrbit x) := continuous_iff_continuousAt.mpr fun t =>
    (hf _ (regular_orbit hx t.1 t.2)).comp hp.continuous.continuousAt
  have hi : Continuous (Function.uncurry I) :=
    hc.mul (Units.continuous_val.comp (hω.comp continuous_snd))
  have hk : HasCompactSupport (Function.uncurry I) := by
    apply HasCompactSupport.of_support_subset_isCompact ((proper_orbit hr hn hx).isCompact_preimage hb)
    intro p h
    exact hs _ fun h0 => h (mul_eq_zero_of_left h0 _)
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

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace Fˣ] [BorelSpace Fˣ] [CharZero F] in
private theorem scalar_translate (x : G) (a : Fˣ) (ν : Measure (Q x))
    (e : glCentralizer x = glCentralizer (scalar a * x)) (f : G → ℂ) :
    orbitalIntegral x ν (fun y => f (scalar a * y)) =
      orbitalIntegral (scalar a * x) (transportOrbitalMeasure e ν) f := by
  rw [orbital_out, orbital_out]
  let I := fun (S : Subgroup G) (μ : Measure (LeftQuotient S)) =>
    ∫ z, f ((Quotient.out z)⁻¹ * (scalar a * x) * Quotient.out z) ∂μ
  have hI (S T : Subgroup G) (hst : S = T) (μ : Measure (LeftQuotient S)) :
      I T (transportOrbitalMeasure hst μ) = I S μ := by subst T; rfl
  refine Eq.trans ?_ (hI _ _ e ν).symm
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have ha : scalar a ∈ Subgroup.center G := (scalarToCenter (n := r) a).property
  rw [← mul_assoc (Quotient.out q)⁻¹, Subgroup.mem_center_iff.mp ha, mul_assoc, mul_assoc, mul_assoc]

section Average

/-- Scalar averaging preserves raw matching when the covering average has
prescribed values on the regular star locus. -/
def KPStarOrbitalAverageStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [MeasurableSpace Fˣ] [BorelSpace Fˣ], 0 < r →
  ∀ (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    let σ := κ.pointwiseMul (determinantTwist H c)
    let S := kpTwistedStarMap hn κ H c
    ∀ D : LocalSplitData (projection σ), letI := D.topology
    ∀ (μ : Measure Fˣ) [μ.IsHaarMeasure] (ω : Fˣ →* ℂˣ), Continuous ω →
    ∀ (f : GeneralLinear r F → ℂ) (φ g : σ.Extension → ℂ),
      Continuous f → HasCompactSupport f → Continuous φ → HasCompactSupport φ →
      (∀ x, IsRegularSemisimple (x ^ n) → KPHeckeIntegralIdentity σ f φ x (S x)) →
      (∀ x, IsRegularSemisimple (x ^ n) → g (S x) = glCentralAverage μ ω (φ ∘ S) x) →
      ∀ x, IsRegularSemisimple (x ^ n) → KPHeckeIntegralIdentity σ (glCentralAverage μ ω f) g x (S x)

set_option maxHeartbeats 1000000 in
theorem kpStarOrbitalAverage : KPStarOrbitalAverageStatement := by
  intro F _ _ _ _ _ r n _ _ hr hn κ H c σ S D
  let := D.topology
  intro μ _ ω hω f φ g hf hk hφ hl hm hg x hx ν hν hInv
  have hx' := kpRegular_of_regular_pow hx
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h, Nat.cast_zero]))
  have hc (y : GeneralLinear r F) (hy : IsRegularSemisimple (y ^ n)) : ContinuousAt (φ ∘ S) y :=
    hφ.continuousAt.comp (kpRegularStarContinuity hn κ H c D y hy)
  have hs (y : GeneralLinear r F) (hy : (φ ∘ S) y ≠ 0) :
      y ^ n ∈ projection σ '' tsupport φ :=
    ⟨S y, subset_tsupport φ hy, projection_kpTwistedStarMap hn κ H c y⟩
  have he : orbitalIntegral x ν (g ∘ S) = orbitalIntegral x ν (glCentralAverage μ ω (φ ∘ S)) := by
    rw [orbital_out, orbital_out]
    apply integral_congr_ae (Eventually.of_forall fun q => hg _ ?_)
    have hz : ((Quotient.out q)⁻¹ * x * Quotient.out q) ^ n = (Quotient.out q)⁻¹ * x ^ n * Quotient.out q := by
      simpa only [inv_inv] using (conj_pow (a := (Quotient.out q)⁻¹) (b := x) (i := n))
    rw [hz]
    exact isRegularSemisimple_conj hx _
  have kpStar_cover_orbital (y : GeneralLinear r F) (ρ : Measure (LeftQuotient (glCentralizer y)))
      (b : σ.Extension → ℂ) : coverOrbitalIntegral σ y (S y) ρ b = orbitalIntegral y ρ (b ∘ S) := by
    rw [orbital_out]
    apply integral_congr_ae (Eventually.of_forall fun q => ?_)
    exact congrArg b (kpTwistedStarMap_conj hn κ H c (Quotient.out q) y).symm
  rw [kpStar_cover_orbital, he, swap_average hr hn' hx ν μ ω hω hc
    (hl.image D.continuous_projection) hs, kpTrace_orbital_glCentralAverage hr hx' ν μ ω hω hf hk,
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall fun a => ?_)
  have ha := (scalarToCenter (n := r) a).property
  have e : glCentralizer x = glCentralizer (scalar a * x) := (kpTrace_centralizer_mul _ x ha).symm
  have hp : (scalar a * x) ^ n = scalar (a ^ n) * x ^ n := by
    have hcomm : Commute (scalar a) x := Matrix.GeneralLinearGroup.scalar_commute a x
    rw [hcomm.mul_pow, map_pow]
  have hy : IsRegularSemisimple ((scalar a * x) ^ n) := by
    rw [hp]
    exact isRegularSemisimple_scalar_mul hx _
  have hh := hm _ hy (transportOrbitalMeasure e ν) (transportOrbitalMeasure_regular e hν)
    (transportOrbitalMeasure_right e hInv)
  rw [hp, kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul,
    kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul, kpStar_cover_orbital,
    ← scalar_translate x a ν e, ← scalar_translate x a ν e] at hh
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (fun z : ℂ => z * (ω a : ℂ)) hh

#check KPStarOrbitalAverageStatement
end Average
end Langlands.KazhdanPatterson
