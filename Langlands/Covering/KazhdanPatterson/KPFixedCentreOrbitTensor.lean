import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitSupport

/-! # Simultaneous factorization of compactly supported orbital integrands -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson

open Global TraceFormula BaseChange JacquetLanglands KTheory NumberField IsDedekindDomain
open MeasureTheory QuotientIntegration Filter
open scoped Classical
open private normalize_central from Langlands.Covering.KazhdanPatterson.KPFixedCentreAdelicOrbit
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (hr : r ≠ 0)
  (δ : AdelicGL.determinantNormOne K r)
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun v : V => GeneralLinear r (KTheory.placeCompletion K v)
local notation "G" => AdelicGL.determinantNormOne K r
local notation "W" => fun v : V => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings v)
local notation "E" => kpAdelicGLEval r
local notation "N" => kpOrbitNormalize (K := K) hr
local notation "A" => twistedCentralizer (MonoidHom.id G) δ
local notation "H" => fun v : V => glCentralizer (kpOrbitEval (K := K) (r := r) v δ)

/-- A pointwise product on representatives integral outside a sufficiently
large set of places. -/
def HasKPOrbitTensor (u : LeftQuotient A → ℂ) (F : ∀ v : V, LeftQuotient (H v) → ℂ) : Prop :=
  HasCompactSupport u ∧ (∀ v, Measurable (F v)) ∧ ∀ᶠ S : Finset V in atTop,
    ∀ x : AdelicGL K r, (∀ v ∉ S, E v x ∈ W v) →
      u (leftQuotientMap A (N x)) = ∏ v ∈ S, F v (leftQuotientMap (H v) (E v x))

variable {hr δ} {u : LeftQuotient (twistedCentralizer (MonoidHom.id (AdelicGL.determinantNormOne K r)) δ) → ℂ}
  {F : ∀ v : KTheory.NumberFieldPlace K, LeftQuotient (glCentralizer (kpOrbitEval (K := K) (r := r) v δ)) → ℂ}

private theorem HasKPOrbitTensor.on_tail (hu : HasKPOrbitTensor hr δ u F) :
    ∀ᶠ S : Finset V in atTop, ∀ B : Set (AdelicGL K r), (∀ b ∈ B, ∀ v ∉ S, E v b ∈ W v) →
      ∀ q ∈ kpAdelicOrbitTail S hr δ B,
        u q = ∏ i : S, F i.val (kpAdelicOrbitCoordinates S δ q i) := by
  filter_upwards [hu.2.2] with S hs
  rintro B hB _ ⟨_, ⟨b, hb, rfl⟩, g, rfl⟩
  let x := kpOrbitInsert S g * b
  have hx (v : V) (hv : v ∉ S) : E v x ∈ W v := by
    rw [show x = kpOrbitInsert S g * b from rfl, map_mul, kpOrbitInsert_eval, dite_eq_right hv, one_mul]
    exact hB b hb v hv
  change u (leftQuotientMap A (N (kpOrbitInsert S g) * N b)) =
    ∏ i : S, F i.val (leftQuotientMap (H i.val) (kpOrbitEval (K := K) (r := r) i.val (N (kpOrbitInsert S g) * N b)))
  rw [← map_mul]
  refine (hs x hx).trans ?_
  rw [← Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (F i.val)
  apply (leftQuotient_mk_eq_mk_iff _ _ _).mpr
  change kpOrbitEval (K := K) (r := r) i.val (N x) * (E i.val x)⁻¹ ∈ glCentralizer (kpOrbitEval (K := K) (r := r) i.val δ)
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  exact normalize_central hr x i.val _

/-- For every sufficiently large finite set there is a scalar valid for
both products. The scalar is allowed to vary with the set of places. -/
theorem HasKPOrbitTensor.pair [LocallyCompactSpace G] [T2Space G]
    [∀ v : V, T2Space (L v)] [∀ v : V, LocallyCompactSpace (L v)]
    [∀ v : V, SecondCountableTopology (L v)] [∀ v : V, MeasurableSpace (L v)]
    [∀ v : V, BorelSpace (L v)]
    (hu : HasKPOrbitTensor hr δ u F) {w : LeftQuotient A → ℂ} {D : ∀ v : V, LeftQuotient (H v) → ℂ}
    (hw : HasKPOrbitTensor hr δ w D)
    (μ : Measure (LeftQuotient A)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ g, MeasurePreserving (rightTranslate A g) μ μ)
    (dL : ∀ v : V, Measure (L v)) [∀ v, (dL v).IsHaarMeasure] [∀ v, (dL v).IsMulRightInvariant]
    (dH : ∀ v : V, Measure (H v)) [∀ v, (dH v).IsHaarMeasure] [∀ v, (dH v).IsMulRightInvariant]
    (ν : ∀ v : V, Measure (LeftQuotient (H v))) (hc : ∀ v, IsCompatible (H v) (dL v) (dH v) (ν v)) :
    ∀ᶠ S : Finset V in atTop, ∃ m : ℂ,
      (∫ q, u q ∂μ) = m * (∏ v ∈ S, ∫ z, F v z ∂ν v) ∧
      (∫ q, w q ∂μ) = m * (∏ v ∈ S, ∫ z, D v z ∂ν v) := by
  obtain ⟨S₀, hS₀⟩ := kpAdelicOrbitTail_of_isCompact hr δ (hu.1.union hw.1)
  filter_upwards [hu.on_tail, hw.on_tail, eventually_ge_atTop S₀] with S hF hD hS
  obtain ⟨B, hB, hB₁, ht, hsub⟩ := hS₀ S hS
  have hp := hasKPOrbitProjection_adelic S hr δ B hB hB₁ μ hμ
  have hclosed (i : S) : IsClosed (H i.val : Set (L i.val)) := by
    change IsClosed {g : L i.val | g⁻¹ * kpOrbitEval (K := K) (r := r) i.val δ * g = kpOrbitEval (K := K) (r := r) i.val δ}
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  obtain ⟨m, hm⟩ := hp.factor hclosed (fun i : S => dL i.val) (fun i => dH i.val)
    (fun i => ν i.val) (fun i => hc i.val)
  have he (f : LeftQuotient A → ℂ) (Y : ∀ v : V, LeftQuotient (H v) → ℂ)
      (hf : tsupport f ⊆ kpAdelicOrbitTail S hr δ B) (hY : ∀ v, Measurable (Y v))
      (h : ∀ q ∈ kpAdelicOrbitTail S hr δ B,
        f q = ∏ i : S, Y i.val (kpAdelicOrbitCoordinates S δ q i)) :
      (∫ q, f q ∂μ) = m * (∏ v ∈ S, ∫ z, Y v z ∂ν v) := by
    have hA : IsClosed (A : Set G) := by
      change IsClosed {g : G | g⁻¹ * δ * g = δ}
      exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
    have hT : MeasurableSet (kpAdelicOrbitTail S hr δ B) :=
      measurableSet_kpOrbitTail A _ _ hA (hB.image (N).continuous)
    have hz (q) (hq : q ∉ kpAdelicOrbitTail S hr δ B) : f q = 0 := by
      by_contra hn
      exact hq (hf (subset_tsupport f hn))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, setIntegral_congr_fun hT h,
      ← Finset.prod_attach]
    exact hm (fun i : S => Y i.val) (fun i => hY i.val)
  exact ⟨m, he u F (fun _ h => hsub (Or.inl h)) hu.2.1 (hF B ht),
    he w D (fun _ h => hsub (Or.inr h)) hw.2.1 (hD B ht)⟩

end Langlands.KazhdanPatterson
