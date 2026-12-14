import Langlands.Covering.KazhdanPatterson.KPFixedCentreLocalFactors

/-! # From adelic products of tests to products on orbital representatives -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open Global TraceFormula BaseChange JacquetLanglands KTheory NumberField IsDedekindDomain
open GeneralLinear MeasureTheory QuotientIntegration Filter
open NormalizedTwoCocycle.Extension (sectionMap projection)
open scoped Classical
open private normalize_central from Langlands.Covering.KazhdanPatterson.KPFixedCentreAdelicOrbit
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "G" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "I" => KTheory.NumberFieldPlace K
local notation "L" => fun v : I => GeneralLinear r (KTheory.placeCompletion K v)
local notation "B" => fun (x : RationalGL K r) (v : I) => baseChange K (KTheory.placeCompletion K v) r x
local notation "T" => fun (x : RationalGL K r) (v : I) => glCentralizer (B x v)
local notation "O" => fun (x : RationalGL K r) => ∀ v : I, LeftQuotient (T x v) → ℂ
local notation "W" => fun v : I => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings v)
local notation "P" => kpAdelicGLEval r
local notation "N" => fun h : r ≠ 0 => kpOrbitNormalize (K := K) h

private theorem outside_finset {ι : Type} {p : ι → Prop} (hp : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ S : Finset ι in atTop, ∀ v ∉ S, p v := by
  have h := eventually_cofinite.mp hp
  filter_upwards [eventually_ge_atTop h.toFinset] with S hS v hv
  by_contra hn
  exact hv (hS (h.mem_toFinset.mpr hn))

/-- The linear test is given by the local factors on matrices integral off
any sufficiently large set. -/
def IsLinearProduct (s : G → ℂ) (f : ∀ v : I, L v → ℂ) : Prop :=
  ∀ᶠ S : Finset I in atTop, ∀ g : G, (∀ v ∉ S, P v g.val ∈ W v) →
    s g = ∏ v ∈ S, f v (P v g.val)

private theorem eval_conj (hr : 0 < r) (x : RationalGL K r) (g : AdelicGL K r) (v : I) :
    P v ((N hr.ne' g)⁻¹ * R x * N hr.ne' g : G).val = (P v g)⁻¹ * B x v * P v g := by
  let a := P v (N hr.ne' g).val
  let b := P v g
  have hc : Commute (a * b⁻¹) (B x v) := normalize_central hr.ne' g v _
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv]
  rw [show P v (R x).val = B x v from kpAdelicGLEval_rational r v x]
  change a⁻¹ * B x v * a = b⁻¹ * B x v * b
  calc
    _ = a⁻¹ * (B x v * (a * b⁻¹)) * b := by group
    _ = _ := by rw [← hc.eq]; group

private theorem eventually_integral (g : G) : ∀ᶠ v in cofinite, P v g.val ∈ W v := by
  let Ψ := kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r
  let y := Ψ.symm g.val
  filter_upwards [y.eventually, eventually_kpNumberFieldTamePlaces (K := K) 1] with v hv ht
  have h : P v g.val = y v := by
    have hy : Ψ y = g.val := Ψ.apply_symm_apply _
    rw [← hy]
    exact kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph 1 r v y
  rw [h]
  simp only [adelicTameLinearLevel, ite_eq_left ht] at hv
  exact hv

/-- Nonvanishing of the product forces nonvanishing at any specified place. -/
theorem IsLinearProduct.support {s : G → ℂ} {f : ∀ v : I, L v → ℂ} (hs : IsLinearProduct s f)
    (v : I) (g : G) (hg : s g ≠ 0) : f v (P v g.val) ≠ 0 := by
  obtain ⟨S, hS, hT, hv⟩ := (hs.and ((outside_finset (eventually_integral g)).and
    (eventually_ge_atTop ({v} : Finset I)))).exists
  rw [hS g hT] at hg
  exact (Finset.prod_ne_zero_iff.mp hg) _ (hv (Finset.mem_singleton_self v))

theorem IsLinearProduct.orbit {s : G → ℂ} {f : ∀ v : I, L v → ℂ} (hs : IsLinearProduct s f)
    (hr : 0 < r) (x : RationalGL K r) {U : O x} (hu : ∀ v, Measurable (U v))
    (he : ∀ v g, U v (leftQuotientMap (T x v) g) = f v (g⁻¹ * B x v * g)) :
    IsOrbitProduct hr x (twistedOrbitFunction (MonoidHom.id _) (R x) s) U := by
  have hx : ∀ᶠ v in cofinite, B x v ∈ W v := by
    filter_upwards [eventually_integral (R x)] with v hv
    rw [show P v (R x).val = B x v from kpAdelicGLEval_rational r v x] at hv
    exact hv
  refine ⟨hu, ?_⟩
  filter_upwards [hs, outside_finset hx] with S hS hT g hg
  change s ((N hr.ne' g)⁻¹ * R x * N hr.ne' g) = _
  rw [hS]
  · apply Finset.prod_congr rfl
    intro v _
    rw [he, eval_conj hr]
  · intro v hv
    rw [eval_conj hr]
    exact (W v).mul_mem ((W v).mul_mem ((W v).inv_mem (hg v hv)) (hT v hv)) (hg v hv)

variable {n : ℕ} [NeZero n] {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "Y" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "J" => kpNumberFieldAdelicProjection D

/-- The covered test is evaluated after multiplying the local lifts and
passing to the quotient by the lifted split centre. -/
def IsCoverProduct (s : Y → ℂ) (f : ∀ v : I, (D.localCocycle v).Extension → ℂ) : Prop :=
  ∀ᶠ S : Finset I in atTop, ∀ g : D.RestrictedLocalCovers, (∀ v ∉ S, g v ∈ D.liftedLevel v) →
    s (q (D.coverMap g)) = ∏ v ∈ S, f v (g v)

private theorem section_lift (g : AdelicGL K r) :
    ∃ y : D.RestrictedLocalCovers, J (D.coverMap y) = g ∧
      ∀ v, y v = sectionMap (D.localCocycle v) (P v g) := by
  let Ψ := kpNumberFieldAdelicLinearHomeomorph (K := K) n r
  let x := Ψ.symm g
  let y : D.RestrictedLocalCovers := ⟨fun v => sectionMap (D.localCocycle v) (x v),
    x.eventually.mono fun v hv => (D.mem_liftedLevel_iff v _).mpr ⟨rfl, hv⟩⟩
  have he : J (D.coverMap y) = g := by
    refine Eq.trans ?_ (Ψ.apply_symm_apply g)
    rw [kpNumberFieldAdelicProjection_apply]
    rfl
  refine ⟨y, he, fun v => ?_⟩
  rw [← he, kpNumberFieldAdelicProjection_apply, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  rfl

variable {D} (ρ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

theorem IsCoverProduct.orbit (hρ : ∀ γ, J (ρ γ) = AdelicGL.rational K r γ)
    {s : Y → ℂ} {f : ∀ v : I, (D.localCocycle v).Extension → ℂ}
    (hs : IsCoverProduct D s f) (hr : 0 < r) (x : RationalGL K r)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement J (ρ (scalar 1 * x ^ n)))
    {z : D.RestrictedLocalCovers} (hz : D.coverMap z = ρ (x ^ n))
    {U : O x} (hu : ∀ v, Measurable (U v))
    (he : ∀ v g, U v (leftQuotientMap (T x v) g) =
      f v ((sectionMap (D.localCocycle v) g)⁻¹ * z v * sectionMap (D.localCocycle v) g)) :
    IsOrbitProduct hr x (kpTraceProjectedOrbit D ρ hρ hr.ne' hOpen hπ 1 x hx hg s) U := by
  refine ⟨hu, ?_⟩
  have ht := eventually_le_adelicTameLinearLevel (r := r) (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces n) (eventually_kpNumberFieldTamePlaces n)
  filter_upwards [hs, outside_finset z.eventually, outside_finset ht] with S hS hz' ht' g h
  obtain ⟨y, hy, hy'⟩ := section_lift D g
  have hP : N hr.ne' g = kpSplitCentreQuotientProjection D hr.ne' (q (D.coverMap y)) :=
    congrArg (N hr.ne') hy.symm
  rw [hP]
  refine (kpTraceProjectedOrbit_mk D ρ hρ hr.ne' hOpen hπ 1 x hx hg s (q (D.coverMap y))).trans ?_
  rw [map_one, one_mul, ← hz, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul, hS]
  · apply Finset.prod_congr rfl
    intro v _
    rw [he, RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, hy']
  · intro v hv
    have hY : y v ∈ D.liftedLevel v := by
      rw [hy']
      exact (D.mem_liftedLevel_iff v _).mpr ⟨rfl, ht' v hv (h v hv)⟩
    exact (D.liftedLevel v).mul_mem ((D.liftedLevel v).mul_mem ((D.liftedLevel v).inv_mem hY)
      (hz' v hv)) hY

end Langlands.KazhdanPatterson.KPTraceCoverData
