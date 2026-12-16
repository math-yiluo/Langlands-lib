import Langlands.Covering.KazhdanPatterson.KPTracePlaceTwist
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Classification.MultisegmentConstituentCharacterTwistCompatibilityProof

/-! # Independent determinant twists in normalized trace comparisons -/

noncomputable section
namespace Langlands.KazhdanPatterson.KPTracePlace
open MeasureTheory HarmonicAnalysis JacquetLanglands TraceFormula
open NormalizedTwoCocycle.Extension (projection inl projection_inl)
open GeneralLinear (determinant scalar)
open Classification (isOpen_ker_mul_of_isOpen)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)

private theorem weight_average {A G : Type} [Group A] [MeasurableSpace A] [Group G]
    (j : A →* G) (μ : Measure A) (ω : A →* ℂˣ) (d : G →* ℂˣ) (f : G → ℂ) (g : G) :
    (∫ a, ((d (j a * g) : ℂ) * f (j a * g)) * (ω a : ℂ) ∂μ) =
      (d g : ℂ) * ∫ a, f (j a * g) * ((ω * d.comp j) a : ℂ) ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul, Units.val_mul, Units.val_mul]
  ring

private theorem weight_conj {G : Type} [Group G] (d : G →* ℂˣ) (g t : G) :
    d (g⁻¹ * t * g) = d t := by
  rw [map_mul, map_mul, map_inv, mul_comm _ (d t), mul_assoc, inv_mul_cancel, mul_one]

set_option maxHeartbeats 1000000 in
/-- Multiplying both tests by smooth characters preserves simultaneous matching
if the characters agree on star images and scalar powers, and the covering
character is trivial on the coefficient group. -/
theorem weight_matches (d : p.Lin →* ℂˣ) (e : p.E →* ℂˣ) (hd : IsOpen (d.ker : Set p.Lin))
    (he : IsOpen (e.ker : Set p.E)) (hk : ∀ z, e (inl p.G z) = 1)
    (hz : ∀ a, e (scalarPowerLift p.G n a) = d (scalar a))
    (hs : ∀ t, e (kpTwistedStarMap p.hn p.K p.H c t) = d t) (x : p.Pair) :
    p.Matches (Character.weightedTest d ((isLocallyConstant_of_isOpen_character_ker d hd).comp Units.val) x.val.1,
      Character.weightedTest e ((isLocallyConstant_of_isOpen_character_ker e he).comp Units.val) x.val.2) := by
  intro ω ho χ hε hχ t ht ν hr hv
  let ω' := ω * d.comp scalar
  let χ' := χ * e.comp (Subgroup.center p.E).subtype
  have ho' : IsOpen (ω'.ker : Set p.Fˣ) := isOpen_ker_mul_of_isOpen ho
    (hd.preimage GeneralLinear.scalarContinuous.continuous)
  have hh := x.property ω' ho' χ' (fun z => by
    dsimp only [χ', MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.subtype_apply]
    rw [hε, hk, mul_one]) (fun a h => by
      dsimp only [χ', ω', MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.subtype_apply]
      rw [hχ a h, hz]) t ht ν hr hv
  let f := glCentralAverage p.μZ ω' x.val.1
  let ft := centerAverage p.νZ χ' x.val.2
  have hl (q) : twistedOrbitFunction (MonoidHom.id p.Lin) t
      (fun g => (d g : ℂ) * f g) q = (d t : ℂ) * twistedOrbitFunction (MonoidHom.id p.Lin) t f q := by
    induction q using Quotient.inductionOn with
    | _ u => simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, weight_conj]
  have hw := funext (weight_average (Subgroup.center p.E).subtype p.νZ χ e x.val.2)
  have hw' := funext (weight_average (scalar (n := r+1)) p.μZ ω d x.val.1)
  unfold glCentralAverage centerAverage
  simp only [Character.weightedTest_apply]
  simp only [Subgroup.subtype_apply] at hw
  rw [hw, hw']
  change (kpWeylDiscriminantFactor (t ^ n) : ℂ) * coverOrbitalIntegral p.G t
    (kpTwistedStarMap p.hn p.K p.H c t) ν (fun g => (e g : ℂ) * ft g) =
      (kpWeylDiscriminantFactor t : ℂ) * orbitalIntegral t ν (fun g => (d g : ℂ) * f g)
  unfold coverOrbitalIntegral orbitalIntegral twistedOrbitalIntegral at hh ⊢
  simp_rw [hl, weight_conj, hs]
  rw [integral_const_mul, integral_const_mul, mul_left_comm, hh, mul_left_comm]

/-- An admissible realization of a unitary determinant twist with the twisting
character trivial on the scalar roots of unity. -/
structure TwistedModel where
  τ : SmoothRep.{0,0,0} ℂ p.Lin
  ha : τ.IsAdmissible
  χ : p.Fˣ →* ℂˣ
  ho : IsOpen (χ.ker : Set p.Fˣ)
  hu : ∀ z, ‖(χ z : ℂ)‖ = 1
  hχ : ∀ z : p.Fˣ, z ^ n = 1 → χ z = 1
  equiv : (twist (χ.comp determinant) p.π.representation).Equiv τ.representation

def twistedLinear (m : p.TwistedModel) (x : p.Test) : ℂ :=
  p.factor * Character.distribution p.μ m.τ.representation m.ha x.1

set_option maxHeartbeats 1100000 in
private theorem weight_term (e : p.E →* ℂˣ) (he : IsOpen (e.ker : Set p.E))
    (hu : ∀ g, ‖(e g : ℂ)‖ = 1) (hk : ∀ z, e (inl p.G z) = 1) (a : p.Term) :
    ∃ b : p.Term, ∀ x : p.Test, p.cover b x = p.cover a (x.1,
      Character.weightedTest e ((isLocallyConstant_of_isOpen_character_ker e he).comp Units.val) x.2) := by
  let L : KPGenuineSmoothRep.{0,0} p.G p.D.topology p.ε := ⟨a.L.obj.twist e he, by
    intro z v
    change (e (inl p.G z) : ℂ) • a.L.obj.representation (inl p.G z) v = _
    rw [hk, Units.val_one, one_smul]
    exact a.L.property z v⟩
  let θ : UnitaryCentralCharacter L.obj.representation :=
    ⟨e.comp (Subgroup.center p.E).subtype * a.χ.character,
      isOpen_ker_mul_of_isOpen (he.preimage continuous_subtype_val) a.χ.isOpen_ker, by
        intro z
        rw [MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul, norm_mul,
          hu, a.χ.norm_eq_one, one_mul], by
        intro z v
        change (e z.val : ℂ) • a.L.obj.representation z.val v = _
        rw [a.χ.acts, smul_smul, MonoidHom.mul_apply, Units.val_mul]
        rfl⟩
  have ha := (isAdmissible_twist_iff e a.L.obj.representation he).mpr a.ha
  refine ⟨⟨L, ha, (isIrreducible_twist_iff e a.L.obj.representation).mpr a.hi, θ⟩,fun x => ?_⟩
  exact Character.distribution_twist_weightedTest p.ν _ a.ha e
    ((isLocallyConstant_of_isOpen_character_ker e he).comp Units.val) ha x.2

set_option maxHeartbeats 1200000 in
theorem untwistModel (m : p.TwistedModel) :
    ∃ T : p.Term → p.Term, ∀ x : p.Pair, ∃ y : p.Pair,
      p.twistedLinear m y.val = p.linear x.val ∧ ∀ a, p.cover (T a) x.val = p.cover a y.val := by
  obtain ⟨η,ho,hη⟩ := exists_smooth_root_of_trivial_on_roots p.hn m.χ m.ho m.hχ
  let d : p.Lin →* ℂˣ := m.χ.comp determinant
  let e := (η⁻¹).comp (determinant.comp (projection p.G))
  have hd : IsOpen (d.ker : Set p.Lin) := m.ho.preimage GeneralLinear.determinantContinuous.continuous
  have he : IsOpen (e.ker : Set p.E) := (isOpen_ker_inv ho).preimage
    ((GeneralLinear.determinantContinuous (n := r+1) (R := p.F)).continuous.comp p.D.continuous_projection)
  have hk (z) : e (inl p.G z) = 1 := by
    dsimp only [e, MonoidHom.comp_apply]
    rw [projection_inl, map_one, map_one]
  have hu (g : p.E) : ‖(e g : ℂ)‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).mp
    rw [← norm_pow, ← Units.val_pow_eq_pow_val]
    change ‖(((η (determinant (projection p.G g)))⁻¹ ^ n : ℂˣ) : ℂ)‖ = _
    rw [inv_pow, ← map_pow, hη, Units.val_inv_eq_inv_val, norm_inv, m.hu, inv_one]
  have hz (z) : e (scalarPowerLift p.G n z) = d⁻¹ (scalar z) := by
    dsimp only [e, d, MonoidHom.comp_apply, MonoidHom.inv_apply]
    rw [projection_scalarPowerLift, map_pow, map_pow, hη]
  have hs (t) : e (kpTwistedStarMap p.hn p.K p.H c t) = d⁻¹ t := by
    dsimp only [e, d, MonoidHom.comp_apply, MonoidHom.inv_apply]
    rw [projection_kpTwistedStarMap, map_pow, hη]
  choose T hT using p.weight_term e he hu hk
  refine ⟨T,fun x => ?_⟩
  let y : p.Pair := ⟨_,p.weight_matches d⁻¹ e (isOpen_ker_inv hd) he hk hz hs x⟩
  refine ⟨y,?_,fun a => hT a x.val⟩
  have ha := (isAdmissible_twist_iff d p.π.representation hd).mpr p.hs.isAdmissible
  have hl := (isLocallyConstant_of_isOpen_character_ker d hd).comp Units.val
  have hf : Character.weightedTest d hl y.val.1 = x.val.1 := by
    ext g
    change (d g : ℂ) * ((d⁻¹ g : ℂ) * x.val.1 g) = _
    rw [← mul_assoc, ← Units.val_mul, MonoidHom.inv_apply, mul_inv_cancel, Units.val_one, one_mul]
  unfold twistedLinear linear
  rw [← Character.distribution_eq_of_equiv p.μ ha m.ha m.equiv,
    Character.distribution_twist_weightedTest p.μ _ p.hs.isAdmissible d hl ha, hf]

/-- Remove independent unitary determinant twists from a normalized summable
comparison, preserving the entire index type. -/
def UntwistComparisonStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} {V ι : Type} [Fintype V] (P : V → KPTracePlace r n c)
    (m : ∀ v, (P v).TwistedModel) (a : ι → ∀ v, (P v).Term),
    (∀ x : ∀ v, (P v).Test, (∀ v, (P v).Matches (x v)) →
      HasSum (fun i => ∏ v, (P v).cover (a i v) (x v)) (∏ v, (P v).twistedLinear (m v) (x v))) →
    ∃ b : ι → ∀ v, (P v).Term, Comparison P b

theorem untwistComparison : UntwistComparisonStatement := by
  intro r n _ c V ι _ P m a h
  choose T hT using fun v => (P v).untwistModel (m v)
  refine ⟨fun i v => T v (a i v), ?_⟩
  intro x hx
  choose y hl hc using fun v => hT v ⟨x v, hx v⟩
  have hh := h (fun v => (y v).val) (fun v => (y v).property)
  simp_rw [hl] at hh
  simp_rw [hc]
  exact hh

end Langlands.KazhdanPatterson.KPTracePlace
