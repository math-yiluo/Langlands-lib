import Langlands.Covering.KazhdanPatterson.KPFixedCentreScalarTransfer
import Langlands.Covering.KazhdanPatterson.KPArchRegularOrbit
import Langlands.Global.SplitCoverLeftCosetProjection

/-! # Averaging scalar orbital transfers at complex places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange TraceFormula QuotientIntegration JacquetLanglands
open GeneralLinear (scalar determinant determinantContinuous)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open private power_orbit from Langlands.Covering.KazhdanPatterson.KPStarOrbitalAverage
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "Q" => fun x : G => LeftQuotient (glCentralizer x)

theorem surjective_units_pow [IsAlgClosed F] (hn : 0 < n) :
    Function.Surjective (fun a : Fˣ => a ^ n) := by
  intro a
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : F) hn
  have h : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hb
    exact a.ne_zero hb.symm
  exact ⟨Units.mk0 b h, Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0])⟩

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  [LocallyCompactSpace Fˣ] [SecondCountableTopology Fˣ]

theorem proper_units_pow_of_surjective (hn : 0 < n) (hs : Function.Surjective (fun a : Fˣ => a ^ n)) :
    IsProperMap (fun a : Fˣ => a ^ n) := by
  let p : Fˣ →* Fˣ := powMonoidHom n
  have hc : Continuous p := continuous_pow n
  apply Global.isProperMap_groupHom_of_finiteKernel hc (p.isOpenMap_of_sigmaCompact hs hc) hs
  have : NeZero n := ⟨hn.ne'⟩
  exact Set.finite_coe_iff.mp (inferInstanceAs (Finite (rootsOfUnity n F)))

variable [LocallyCompactSpace (GeneralLinear r F)] [SecondCountableTopology (GeneralLinear r F)]

/-- The determinant bounds the scalar, after which the regular orbit bounds
the conjugating coset. -/
theorem proper_scalar_orbit_of_surjective (hr : 0 < r) (hs : Function.Surjective (fun a : Fˣ => a ^ r))
    {x : G} (hx : IsRegularSemisimple x) : IsProperMap (kpTraceLocalScalarOrbit x) := by
  let j : (Q) x → G := twistedOrbitFunction (MonoidHom.id G) x id
  have hj : Topology.IsClosedEmbedding j :=
    (isClosed_regularSemisimpleOrbit x hx).isClosedEmbedding_subtypeVal.comp
      (regularSemisimpleOrbitHomeomorph x hx).isClosedEmbedding
  have hsc : Continuous (scalar (n := r) (R := F)) := GeneralLinear.scalarContinuous.continuous
  have hc : Continuous (kpTraceLocalScalarOrbit x) :=
    (hsc.comp continuous_snd).mul (hj.continuous.comp continuous_fst)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun {V} hV => ?_⟩
  let B := kpTraceScalarBound {x} V
  have hb : IsCompact B := by
    have hd : Continuous (determinant (n := r) (R := F)) := determinantContinuous.continuous
    apply (proper_units_pow_of_surjective hr hs).isCompact_preimage
    change IsCompact (Set.image2 (fun a b : Fˣ => a / b) (determinant '' V) (determinant '' {x}))
    rw [← Set.image_prod]
    exact ((hV.image hd).prod (isCompact_singleton.image hd)).image (continuous_fst.div' continuous_snd)
  let t (p : Fˣ × G) := (scalar p.1 : G)⁻¹ * p.2
  have ht : Continuous t := (hsc.comp continuous_fst).inv.mul continuous_snd
  refine ((hj.isCompact_preimage ((hb.prod hV).image ht)).prod hb).of_isClosed_subset
    (hV.isClosed.preimage hc) ?_
  rintro ⟨q,a⟩ ha
  induction q using Quotient.inductionOn with
  | h g =>
    change scalar a * (g⁻¹ * x * g) ∈ V at ha
    have hB : a ∈ B := kpTraceScalarBound_mem (Set.mem_singleton x) g ha
    exact ⟨⟨(a, scalar a * (g⁻¹ * x * g)), ⟨hB, ha⟩, inv_mul_cancel_left _ _⟩, hB⟩

theorem proper_scalar_orbit_pow_of_surjective (hr : 0 < r) (hn : 0 < n)
    (hs : ∀ k : ℕ, 0 < k → Function.Surjective (fun a : Fˣ => a ^ k))
    {x : G} (hx : IsRegularSemisimple (x ^ n)) :
    IsProperMap (fun t => kpTraceLocalScalarOrbit x t ^ n) := by
  have h (T : Subgroup G) (e : glCentralizer (x ^ n) = T) :
      IsProperMap (fun t : LeftQuotient T × Fˣ => scalar (t.2 ^ n) *
        ((Quotient.out t.1)⁻¹ * x ^ n * Quotient.out t.1)) := by
    subst T
    convert (proper_scalar_orbit_of_surjective hr (hs r hr) hx).comp
      (isProperMap_id.prodMap (proper_units_pow_of_surjective hn (hs n hn))) using 1
    funext t
    exact congrArg (fun g => scalar (t.2 ^ n) * twistedOrbitFunction (MonoidHom.id G) (x ^ n) id g)
      (Quotient.out_eq t.1)
  convert h _ (glCentralizer_pow_of_regular hx) using 1
  funext t
  exact power_orbit t.1 t.2

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

theorem scalarOrbit_average {x : G} (hx : IsRegularSemisimple x)
    (ν : Measure ((Q) x)) [IsFiniteMeasureOnCompacts ν]
    (m : Measure Fˣ) [IsFiniteMeasureOnCompacts m] (χ : Fˣ →* ℂˣ) (hχ : Continuous χ)
    {f : G → ℂ} (hf : Continuous f) (hs : HasCompactSupport (f ∘ kpTraceLocalScalarOrbit x)) :
    orbitalIntegral x ν (glCentralAverage m χ f) =
      ∫ a, orbitalIntegral x ν (fun g => f (scalar a * g)) * (χ a : ℂ) ∂m := by
  have := leftQuotient_secondCountableTopology (glCentralizer x)
  have := leftQuotient_locallyCompactSpace (glCentralizer x)
  have : T2Space ((Q) x) := (regularSemisimpleOrbitHomeomorph x hx).symm.t2Space
  let I (q : (Q) x) (a : Fˣ) := f (kpTraceLocalScalarOrbit x (q,a)) * (χ a : ℂ)
  have hj : Continuous (twistedOrbitFunction (MonoidHom.id G) x id) :=
    (continuous_subtype_val.comp (regularSemisimpleOrbitHomeomorph x hx).continuous)
  have hc : Continuous (kpTraceLocalScalarOrbit x) :=
    (GeneralLinear.scalarContinuous.continuous.comp continuous_snd).mul (hj.comp continuous_fst)
  have hi : Continuous (Function.uncurry I) :=
    (hf.comp hc).mul (Units.continuous_val.comp (hχ.comp continuous_snd))
  have hk : HasCompactSupport (Function.uncurry I) := hs.mul_right
  have he := integral_integral_swap (μ := ν) (ν := m) (f := I)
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

/-- Average the identity for scalar translates, allowing support of the
second test to be controlled only after taking the power. -/
def ScalarAverageTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
    [LocallyCompactSpace Fˣ] [SecondCountableTopology Fˣ] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    {r n : ℕ} [LocallyCompactSpace (GeneralLinear r F)] [SecondCountableTopology (GeneralLinear r F)],
    0 < r → 0 < n → (∀ k : ℕ, 0 < k → Function.Surjective (fun a : Fˣ => a ^ k)) →
    ∀ {x : GeneralLinear r F} {d d' : ℂ} {f g : GeneralLinear r F → ℂ},
    IsRegularSemisimple (x ^ n) → HasScalarOrbitalTransfer x d d' f g →
    Continuous f → HasCompactSupport f → Continuous g →
    (∃ B : Set (GeneralLinear r F), IsCompact B ∧ ∀ y, g y ≠ 0 → y ^ n ∈ B) →
    ∀ (m : Measure Fˣ) [IsFiniteMeasureOnCompacts m] (χ : Fˣ →* ℂˣ), Continuous χ →
    ∀ (ν : Measure (LeftQuotient (glCentralizer x))), ν.Regular →
      (∀ y, MeasurePreserving (rightTranslate _ y) ν ν) →
      d * orbitalIntegral x ν (glCentralAverage m χ f) =
        d' * orbitalIntegral x ν (glCentralAverage m χ g)

theorem scalarAverageTransfer : ScalarAverageTransferStatement := by
  rintro F _ _ _ _ _ _ _ _ r n _ _ hr hn hs x d d' f g hx h hf hfc hg ⟨B,hB,hgB⟩ m _ χ hχ ν hν hi
  have hx' := kpRegular_of_regular_pow hx
  have : T2Space (LeftQuotient (glCentralizer x)) :=
    (regularSemisimpleOrbitHomeomorph x hx').symm.t2Space
  have hf' : HasCompactSupport (f ∘ kpTraceLocalScalarOrbit x) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((proper_scalar_orbit_of_surjective hr (hs r hr) hx').isCompact_preimage hfc)
    exact fun _ hy => subset_tsupport f hy
  have hg' : HasCompactSupport (g ∘ kpTraceLocalScalarOrbit x) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((proper_scalar_orbit_pow_of_surjective hr hn hs hx).isCompact_preimage hB)
    exact fun _ hy => hgB _ hy
  rw [scalarOrbit_average hx' ν m χ hχ hf hf',scalarOrbit_average hx' ν m χ hχ hg hg',
    ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [← mul_assoc, ← mul_assoc, h a ν hν hi]

end Langlands.KazhdanPatterson.KPArchRadial
