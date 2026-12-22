import Langlands.Covering.KazhdanPatterson.KPArchJointCancellation
import Langlands.Covering.KazhdanPatterson.KPJointSplitPair
import Langlands.Covering.KazhdanPatterson.KPArchRegularMatch

/-! # Vanishing on split orbits with eigenvalues of equal modulus -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open scoped Classical Matrix.Norms.Operator NNReal
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField Global Function
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {𝕜 : Type} [RCLike 𝕜]
local notation "M" => GeneralLinear 2 𝕜

/-- Split regular classes whose two eigenvalues have equal absolute value. -/
def HasEqualModulusSplit (g : M) : Prop :=
  ∃ (p : M) (a b : 𝕜ˣ), p⁻¹ * g * p = triangle a b 0 ∧ a ≠ b ∧ ‖(a : 𝕜)‖ = ‖(b : 𝕜)‖

theorem HasSplitPower.equalModulus {g : M} (h : HasSplitPower 1 g) (ht : g.val.trace = 0) :
    HasEqualModulusSplit g := by
  obtain ⟨p,a,b,hp,hab⟩ := h
  refine ⟨p,a,b,hp,by simpa using hab,?_⟩
  have he := congrArg (fun x : M => x.val.trace) hp
  simp only [Units.val_mul, Matrix.trace_units_conj', ht, triangle_val, Matrix.trace_fin_two] at he
  change 0 = (a : 𝕜) + b at he
  rw [eq_neg_of_add_eq_zero_left he.symm, norm_neg]

theorem complex_equalModulus {g : GeneralLinear 2 ℂ} (hr : IsRegularSemisimple g)
    (ht : g.val.trace = 0) : HasEqualModulusSplit g :=
  (complex_hasSplitPower (n := 1) (by rwa [pow_one])).equalModulus ht

theorem real_equalModulus {g : GeneralLinear 2 ℝ} (hr : IsRegularSemisimple g)
    (ht : g.val.trace = 0) (hd : g.val.det < 0) : HasEqualModulusSplit g := by
  apply HasSplitPower.equalModulus _ ht
  exact hasSplitPower_of_sqrt (by rwa [pow_one]) _ (Real.sq_sqrt (by nlinarith))

variable {K : Type} [Field K] [NumberField K] (P : ArchimedeanPlaceModel K 𝕜)
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun v : I => GeneralLinear 2 (placeCompletion K (.inr v))
local notation "G" => InfiniteAdelicGL K 2
local notation "e" => modelIso P
local notation "B" => baseChange K (placeCompletion K (.inr P.place)) 2
private theorem model_regular_trace {x : GeneralLinear 2 K} (hr : IsRegularSemisimple x)
    (ht : x.val.trace = 0) : IsRegularSemisimple (e (B x)) ∧ (e (B x)).val.trace = 0 := by
  rw [modelIso_apply]
  let i : K →+* InfinitePlace.Completion P.place := algebraMap K (placeCompletion K (.inr P.place))
  let j := P.ringEquiv.toRingHom
  change ((x.val.map i).map j).charpoly.Separable ∧ ((x.val.map i).map j).trace = 0
  rw [Matrix.charpoly_map, Matrix.charpoly_map, ← AddMonoidHom.map_trace,
    ← AddMonoidHom.map_trace, ht, map_zero, map_zero]
  exact ⟨Polynomial.Separable.map (Polynomial.Separable.map hr), rfl⟩

theorem model_complex_equalModulus (p : ArchimedeanPlaceModel K ℂ) {x : GeneralLinear 2 K}
    (hr : IsRegularSemisimple x) (ht : x.val.trace = 0) :
    HasEqualModulusSplit (modelIso p (baseChange K (placeCompletion K (.inr p.place)) 2 x)) := by
  obtain ⟨hr',ht'⟩ := model_regular_trace p hr ht
  exact complex_equalModulus hr' ht'

theorem model_real_equalModulus (p : ArchimedeanPlaceModel K ℝ) {x : GeneralLinear 2 K}
    (hr : IsRegularSemisimple x) (ht : x.val.trace = 0)
    (hd : p.ringEquiv (algebraMap K (placeCompletion K (.inr p.place)) x.val.det) < 0) :
    HasEqualModulusSplit (modelIso p (baseChange K (placeCompletion K (.inr p.place)) 2 x)) := by
  obtain ⟨hr',ht'⟩ := model_regular_trace p hr ht
  apply real_equalModulus hr' ht'
  rw [modelIso_apply]
  let i : K →+* InfinitePlace.Completion p.place := algebraMap K (placeCompletion K (.inr p.place))
  change (p.ringEquiv.toRingHom.mapMatrix (i.mapMatrix x.val)).det < 0
  rw [← RingHom.map_det, ← RingHom.map_det]
  exact hd


private theorem model_bi {f : (L) P.place → ℂ} (hf : IsSphericalTest P.place f) :
    BiUnitaryIn (modelIso P) f := by
  cases P with
  | ofIsReal hv => exact hf.2.2.1 hv
  | ofIsComplex hv => exact hf.2.2.2 hv

private theorem equalModulus_dilate {f : (L) P.place → ℂ} (hf : IsSphericalTest P.place f)
    {a b : 𝕜ˣ} (hab : ‖(a : 𝕜)‖ = ‖(b : 𝕜)‖) (r : ℝ) :
    ∃ c : 𝕜ˣ, ∀ z : 𝕜, f ((e).symm (dilate r (triangle a b z))) = f ((e).symm (triangle c c z)) := by
  let c := Units.mk0 ((Real.exp r : 𝕜) * (a : 𝕜))
    (mul_ne_zero (RCLike.ofReal_ne_zero.mpr (Real.exp_pos r).ne') a.ne_zero)
  have hc : ‖(c : 𝕜)‖ = Real.exp r * ‖(a : 𝕜)‖ := by
    simp only [c, Units.val_mk0, norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  have h (g : M) := eq_profile (f := f ∘ (e).symm) (model_bi P hf) g
  refine ⟨c,fun z => (h _).trans (Eq.trans ?_ (h _).symm)⟩
  rw [radius_dilate, radius_triangle, radius_triangle, ← hab, ← sq, ← sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), project_dilate, excess_triangle,
    excess_triangle, ← hab, div_self (norm_pos_iff.mpr a.ne_zero).ne',
    div_self (norm_pos_iff.mpr c.ne_zero).ne', hc]

private local instance ms : MeasurableSpace 𝕜 := borel _
private local instance bs : BorelSpace 𝕜 := ⟨rfl⟩
variable (ν : Measure 𝕜) [ν.IsAddHaarMeasure]
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
  [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  (s : KPSplitPair K)
  (h : let t := s.tests K (factors P)
       placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
local notation "A" => signedJointSource P μ s

include h ν in
theorem signed_equalModulus_triangle (t : ℝ≥0ˣ) (y : ∀ v : I, (L) v)
    {a b : 𝕜ˣ} (hab : ‖(a : 𝕜)‖ = ‖(b : 𝕜)‖) :
    (∫ z, splitTranslate A t (update y P.place ((e).symm (triangle a b z))) ∂ν) = 0 := by
  let u := fun v : I => splitScalar v t * y v
  have hf := signedJointSource_spherical P μ s
  obtain ⟨c,hc⟩ := equalModulus_dilate P (hf.2.2 P.place u) hab (splitShift K t)
  refine Eq.trans ?_ ((fullAverage_signed_shear P ν μ s h).triangle P ν hf u c)
  apply integral_congr_ae
  filter_upwards with z
  refine Eq.trans ?_ (hc z)
  apply congrArg A
  funext v
  by_cases hv : v = P.place
  · subst v
    rw [update_self, update_self]
    apply (e).injective
    rw [modelIso_splitScalar, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  · rw [update_of_ne hv, update_of_ne hv]

include h ν in
/-- Scalar translations of the signed test have zero orbital integral with any
fixed complementary coordinates at a split pair of equal modulus. -/
theorem signed_equalModulus_orbit (t : ℝ≥0ˣ) (y : ∀ v : I, (L) v) (x : GeneralLinear 2 K)
    (hx : HasEqualModulusSplit (modelIso P (baseChange K (placeCompletion K (.inr P.place)) 2 x)))
    (η : Measure (LeftQuotient (glCentralizer (B x)))) [η.Regular]
    (hi : ∀ g, MeasurePreserving (rightTranslate _ g) η η) :
    (∫ q, splitTranslate A t (update y P.place (linearOrbit x P.place q)) ∂η) = 0 := by
  obtain ⟨p,a,b,hp,hab,hn⟩ := hx
  let f := fun u => splitTranslate A t (update y P.place u)
  have hf : IsSphericalTest P.place f := ((signedJointSource_spherical P μ s).splitTranslate t).2.2 _ _
  obtain ⟨d,hd⟩ := split_power_orbital (e) (B x) p hp hab η hi ν
  have he := hd 1 (by simpa using hab) (f ∘ (e).symm) (hf.1.comp (e).symm.continuous)
    (sliceInvariant_of_bi (model_bi P hf))
  simp only [pow_one, comp_apply, ContinuousMulEquiv.symm_apply_apply] at he
  rw [sqrt_weyl_split _ p hp, show (∫ z, f ((e).symm (triangle a b z)) ∂ν) = 0 from
    signed_equalModulus_triangle P ν μ s h t y hn, smul_zero] at he
  have ho : orbitalIntegral (B x) η f = 0 := (smul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (splitScale_ne hab)))
  refine Eq.trans ?_ ho
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h g => rfl

end Langlands.KazhdanPatterson.KPArchRadial
