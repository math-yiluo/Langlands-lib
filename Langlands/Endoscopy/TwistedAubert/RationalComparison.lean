import Langlands.Endoscopy.TwistedAubert.AnalyticCompact

/-! # Specialization of rational intertwining families -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Filter _root_.Topology GeneralLinear NormalizedIntertwining
universe u v

/-- Remove the unit in a scalar composite, leaving a power of the parameter.
The forward operator is unchanged. -/
theorem AnalyticComparison.of_scalar {V W : Type v} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {a : ℂ → V →ₗ[ℂ] W} {b : ℂ → W →ₗ[ℂ] V}
    (ha : AnalyticOperator a) (hb : AnalyticOperator b) {c : ℂ → ℂ}
    (hc : AnalyticAt ℂ c 0) (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z ≠ 0 ∧
      (∀ x, b z (a z x) = c z • x) ∧ (∀ y, a z (b z y) = c z • y)) :
    ∃ (d : ℕ) (C : AnalyticComparison V W d), C.f = a := by
  have hn : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), c z = 0 := by
    intro h
    obtain ⟨z,h₁,h₂⟩ := (he.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact h₁.1 h₂
  obtain ⟨d,q,hq,h₀,hh⟩ := hc.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  have hu : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (q z)⁻¹ * c z = z ^ d := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hh,hq.continuousAt.eventually_ne h₀] with z hz hne
    rw [hz,smul_eq_mul,sub_zero,mul_comm (z ^ d),← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  refine ⟨d,⟨a,fun z => (q z)⁻¹ • b z,ha,hb.scale (hq.inv h₀),?_,?_⟩,rfl⟩
  · filter_upwards [he,hu] with z hz heq
    intro x
    rw [LinearMap.smul_apply,hz.2.1,smul_smul,heq]
  · filter_upwards [he,hu] with z hz heq
    intro y
    rw [LinearMap.smul_apply,map_smul,hz.2.2,smul_smul,heq]

namespace CompactVariation
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {n : ℕ} {B C : BlockShape n} {π : Blocks.{u,v} T B} {τ : Blocks.{u,v} T C}
    {κ : Type} [Fintype κ] {θ : (κ → ℂ) → Fin B.length → ℂ}
    {η : (κ → ℂ) → Fin C.length → ℂ}
    (P : RationalFamily π τ θ η) (Q : RationalFamily τ π η θ)

/-- The value on the fixed models at parameter zero, wherever regular. -/
def fixedValue (t : κ → ℂ) : induced T B π 0 →ₗ[ℂ] induced T C τ 0 :=
  (extendParameterEquiv τ (η t) 0).toLinearMap.comp
    ((P.value t).toLinearMap.comp (extendParameterEquiv π 0 (θ t)).toLinearMap)

theorem fixed_numerator (t : κ → ℂ) (ht : P.IsRegularAt t) (x : induced T B π 0) :
    P.fixedNumerator (parameterPoint T t) x = P.denAt t • fixedValue P t x := by
  rw [P.fixedNumerator_parameterPoint]
  unfold fixedValue
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Representation.IntertwiningMap.coe_toLinearMap]
  rw [RationalFamily.value,Representation.IntertwiningMap.smul_apply,map_smul,smul_smul,
    mul_inv_cancel₀ (show P.denAt t ≠ 0 from ht),one_smul]

theorem numerator_composite (t : κ → ℂ) (hp : P.IsRegularAt t) (hq : Q.IsRegularAt t)
    (h : ∀ x, Q.value t (P.value t x) = x) (x : induced T B π 0) :
    Q.fixedNumerator (parameterPoint T t) (P.fixedNumerator (parameterPoint T t) x) =
      (P.denAt t * Q.denAt t) • x := by
  rw [fixed_numerator P t hp,map_smul,fixed_numerator Q t hq,smul_smul]
  congr 1
  change extendParameterEquiv π (θ t) 0 (Q.value t (extendParameterEquiv τ 0 (η t)
    (extendParameterEquiv τ (η t) 0 (P.value t (extendParameterEquiv π 0 (θ t) x))))) = x
  rw [cancel,h,cancel]

/-- The rational presentations are regular with inverse values along the
punctured curve. No regularity at the central parameter is required here. -/
def InverseAlong (t : ℂ → κ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), P.IsRegularAt (t z) ∧ Q.IsRegularAt (t z) ∧
    (∀ x, Q.value (t z) (P.value (t z) x) = x) ∧
    (∀ y, P.value (t z) (Q.value (t z) y) = y)

theorem comparison {t : ℂ → κ → ℂ} (ht : AnalyticAt ℂ t 0) (he : InverseAlong P Q t) :
    ∃ (d : ℕ) (D : AnalyticComparison (induced T B π 0) (induced T C τ 0) d),
      D.f = fun z => P.fixedNumerator (parameterPoint T (t z)) := by
  apply AnalyticComparison.of_scalar (numerator P ht) (numerator Q ht)
    ((denominator P ht).mul (denominator Q ht))
  filter_upwards [he] with z hz
  obtain ⟨hp,hq,hu,hv⟩ := hz
  refine ⟨mul_ne_zero hp hq,numerator_composite P Q _ hp hq hu,?_⟩
  rw [mul_comm]
  exact numerator_composite Q P _ hq hp hv

set_option maxHeartbeats 1000000 in
theorem common {t : ℂ → κ → ℂ} (ht : AnalyticAt ℂ t 0) (he : InverseAlong P Q t)
    (hs : AnalyticAt ℂ (fun z => θ (t z)) 0) (hr : AnalyticAt ℂ (fun z => η (t z)) 0)
    (h₁ : θ (t 0) = 0) (h₂ : η (t 0) = 0)
    {a : ℂ → Module.End ℂ (induced T B π 0)} {b : ℂ → Module.End ℂ (induced T C τ 0)}
    (ha : AnalyticOperator a) (hb : AnalyticOperator b)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ x, fixedValue P (t z) (a z x) =
      b z (fixedValue P (t z) x)) :
    letI := T.topology
    CommonFactors (Rep.of (induced T B π 0).representation) (a 0)
      (Rep.of (induced T C τ 0).representation) (b 0) := by
  let := T.topology
  obtain ⟨d,D,hD⟩ := comparison P Q ht he
  apply AnalyticComparison.common D
  · intro g
    refine ⟨_,_,translate_analytic π g hs,translate_analytic τ g hr,?_,?_,?_⟩
    · rw [h₁,translate_zero]
    · rw [h₂,translate_zero]
    · rw [hD]
      exact Eventually.of_forall fun z => numerator_translate P g (t z)
  · refine ⟨a,b,ha,hb,rfl,rfl,?_⟩
    rw [hD]
    filter_upwards [he,h] with z hz hk
    intro x
    rw [fixed_numerator P _ hz.1,fixed_numerator P _ hz.1,hk,map_smul]

end CompactVariation
end Langlands.Endoscopy.TwistedAubert
