import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInducingLift
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMoments
import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Representation.Archimedean.CompactRepresentativeDensity

/-! # Detecting the refined inducing comparison by compact moments -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.InducingMap

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis MeasureTheory
open Langlands.CompactRepresentativeWeights
open scoped _root_.Topology
open private mem_of_finiteWeight_integral from Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure

universe u v b d e

private theorem eq_of_moments {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    (ρ : Measure K) [ρ.IsHaarMeasure] [IsProbabilityMeasure ρ]
    {f g : K → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : C(K, ℂ), IsLeftFinite a → (∫ k, a k * f k ∂ρ) = ∫ k, a k * g k ∂ρ)
    (k : K) : f k = g k := by
  let F : C(K, ℂ) := ⟨_, hf.sub hg⟩
  have hF (a : C(K, ℂ)) (ha : a ∈ finiteWeights (K := K)) :
      (∫ k, a k • F k ∂ρ) ∈ (⊥ : Submodule ℂ ℂ) := by
    have h₁ : Integrable (fun k => a k * f k) ρ := (a.continuous.mul hf).integrable_of_hasCompactSupport
      (μ := ρ) (HasCompactSupport.of_compactSpace _)
    have h₂ : Integrable (fun k => a k * g k) ρ := (a.continuous.mul hg).integrable_of_hasCompactSupport
      (μ := ρ) (HasCompactSupport.of_compactSpace _)
    change (∫ k, a k * (f k - g k) ∂ρ) = 0
    simp only [mul_sub, integral_sub h₁ h₂, h a ha, sub_self]
  exact sub_eq_zero.mp (mem_of_finiteWeight_integral ρ (dense_finiteWeights_of_haar ρ) ⊥
    (by simp) F hF k)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {w : WeylLift P Q} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {υ : HilbertRepresentation.{v,e} B.zeroLeviSubgroup}
  {β : B.ComplexDual} {α : A.ComplexDual}

/-- Evaluation on the smooth vectors of the inducing Hilbert representation. -/
def atOne (a : InducingMap σ τ α) : HilbertSmooth P.zeroLevi σ →ₗ[ℂ] τ.Space :=
  (LinearMap.proj (1 : P.zeroLeviSubgroup)).comp
    ((A.normalizedInductionSmooth τ α).subtype.comp
      (a.j.comp (HilbertSmooth.toSmooth P.zeroLevi σ).toLinearMap))

theorem continuous_read (a : InducingMap σ τ α) (ha : Continuous a.atOne) (x : P.ComplexDual) :
    Continuous[P.smoothInductionTopology σ x, inferInstance] (a.read x 1) := by
  let _ := P.smoothInductionTopology σ x
  let V := fun F : P.normalizedInductionSmooth σ x =>
    (HilbertSmooth.toSmooth P.zeroLevi σ).symm (value x 1 σ F)
  have hv : Continuous V := by
    rw [HilbertSmooth.continuous_iff]
    intro w
    refine (continuous_derivative_one σ x w).congr fun F => ?_
    exact (HilbertSmooth.coordinates_apply P.zeroLevi σ (V F) w).symm
  exact ha.comp hv

variable (b : InducingMap (w.act σ) υ β) (E : τ.Space ≃L[ℂ] υ.Space)
  (hc : Continuous b.atOne)
  (hadm : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)

private def moment (a : C(Q.zeroLevi.maximalCompact, ℂ)) (ha : IsLeftFinite a)
    (d : τ.Space →L[ℂ] ℂ) : σ.Space →L[ℂ] ℂ :=
  compactMoment Q.zeroLevi (w.act σ) Q.zeroLevi.maximalCompactHaar hadm a ha
    (d.comp (E.symm.toContinuousLinearMap.comp ⟨b.atOne, hc⟩))

private theorem moment_apply (a : C(Q.zeroLevi.maximalCompact, ℂ)) (ha : IsLeftFinite a)
    (d : τ.Space →L[ℂ] ℂ) (v : smoothVectorsFrechet Q.zeroLevi (w.act σ).toFrechet) :
    moment b E hc hadm a ha d v.val =
      ∫ k : Q.zeroLevi.maximalCompact, a k * d (E.symm ((b.j v).val k.val⁻¹))
        ∂Q.zeroLevi.maximalCompactHaar := by
  let u := (HilbertSmooth.toSmooth Q.zeroLevi (w.act σ)).symm v
  change moment b E hc hadm a ha d (HilbertSmooth.derivative Q.zeroLevi (w.act σ) [] u) = _
  rw [moment, compactMoment_apply]
  apply integral_congr_ae
  filter_upwards with k
  have he := b.eval v (HilbertSmooth.toSmooth Q.zeroLevi (w.act σ)
    (HilbertSmooth.action Q.zeroLevi (w.act σ) k.val u)) k.val⁻¹ (by rw [inv_inv]; rfl)
  exact congrArg (fun y => a k * d (E.symm y)) he

variable {I : Type v} (d : I → τ.Space →L[ℂ] ℂ)
  (hd : ∀ x y, (∀ i, d i x = d i y) → x = y)
  {ω' : Module.Dual ℂ (w.act σ).Space} {Λ' : Module.Dual ℂ (B.normalizedInductionSmooth υ β)}
  (hΛ' : ∀ v, Λ' (b.j v) = ω' v.val)

include hd in
private theorem detect (v : smoothVectorsFrechet Q.zeroLevi (w.act σ).toFrechet)
    (f : B.normalizedInductionSmooth υ β)
    (ht : ∀ i (a : C(Q.zeroLevi.maximalCompact, ℂ)) (ha : IsLeftFinite a),
      (∫ k : Q.zeroLevi.maximalCompact, a k * d i (E.symm (f.val k.val⁻¹))
        ∂Q.zeroLevi.maximalCompactHaar) = moment b E hc hadm a ha (d i) v.val) :
    f = b.j v := by
  have := t2Space_group Q.zeroLevi
  apply ext_compact υ β
  intro k
  apply E.symm.injective
  apply hd
  intro i
  have cont (F : B.normalizedInductionSmooth υ β) :
      Continuous fun k : Q.zeroLevi.maximalCompact => d i (E.symm (F.val k.val⁻¹)) :=
    (d i).continuous.comp (E.symm.continuous.comp
      ((ParabolicPair.continuous_of_mem_normalizedInductionSmooth F.property).comp
        continuous_subtype_val.inv))
  have h := eq_of_moments Q.zeroLevi.maximalCompactHaar (cont f) (cont (b.j v))
    (fun a ha => (ht i a ha).trans (moment_apply b E hc hadm a ha (d i) v)) k⁻¹
  simpa only [Subgroup.coe_inv, inv_inv] using h

/-- Tests using every left-finite weight and a separating family of coefficient forms. -/
def tests (hd : ∀ x y, (∀ i, d i x = d i y) → x = y)
    (hΛ' : ∀ v, Λ' (b.j v) = ω' v.val) :
    w.InducingTests σ τ υ β E Q.zeroLevi.maximalCompactHaar ω' Λ' where
  I := I × {a : C(Q.zeroLevi.maximalCompact, ℂ) // IsLeftFinite a}
  m k := k.val⁻¹
  continuous := continuous_subtype_val.inv
  compact k := (show ∀ m : Q.zeroLeviSubgroup, m ∈ Q.zeroLevi.maximalCompact →
      (m : G) ∈ R.maximalCompact by rw [Q.zeroLevi_maximalCompact]; exact fun _ h => h)
        k.val⁻¹ (Q.zeroLevi.maximalCompact.inv_mem k.property)
  t i k := i.2.val k • d i.1
  cont i := i.2.val.continuous.smul continuous_const
  bound i := (i.2.val.continuous.smul (continuous_const (y := d i.1))).norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  L i := moment b E hc hadm i.2.val i.2.property (d i.1)
  detect v hv f h := by
    rw [detect b E hc hadm d hd ⟨v,hv⟩ f (fun i a ha => h (i, ⟨a,ha⟩))]
    exact hΛ' ⟨v,hv⟩

variable (a : InducingMap σ τ α)
  (he : ∀ v : smoothVectorsFrechet P.zeroLevi σ.toFrechet,
    ∃ u : smoothVectorsFrechet Q.zeroLevi (w.act σ).toFrechet,
      u.val = v.val ∧ E ((a.j v).val 1) = (b.j u).val 1)

include he in
private theorem eval_eq (v : smoothVectorsFrechet P.zeroLevi σ.toFrechet)
    (u : smoothVectorsFrechet Q.zeroLevi (w.act σ).toFrechet) (hu : u.val = v.val)
    (m : Q.zeroLeviSubgroup) : E ((a.j v).val (w.levi m)) = (b.j u).val m := by
  let v' : smoothVectorsFrechet P.zeroLevi σ.toFrechet :=
    ⟨_, action_mem_smoothVectorsFrechet (w.levi m)⁻¹ v.property⟩
  obtain ⟨u', hu', h⟩ := he v'
  have h' : u'.val = (w.act σ).action m⁻¹ u.val := by
    rw [hu', hu]
    change σ.action (w.levi m)⁻¹ v.val = σ.action (w.levi m⁻¹) v.val
    rw [map_inv w.levi]
  rw [← a.eval v v' _ rfl, ← b.eval u u' m h']
  exact h

include he in
/-- A comparison on inducing vectors at the identity gives every compact test on
the lifted source. Both evaluation maps use the smooth vector topology. -/
theorem tests_lifts (ha : Continuous a.atOne)
    {ω : Module.Dual ℂ σ.Space} {Λ : Module.Dual ℂ (A.normalizedInductionSmooth τ α)}
    (hΛ : ∀ v, Λ (a.j v) = ω v.val) (x : P.ComplexDual) :
    (b.tests E hc hadm d hd hΛ').Lifts x ω Λ := by
  apply a.lifts _ (a.continuous_read ha x) hΛ
  rintro ⟨i, t, ht⟩ v
  obtain ⟨u, hu, _⟩ := he v
  change (∫ k : Q.zeroLevi.maximalCompact, t k * d i ((a.j v).val (w.levi k.val⁻¹))
    ∂Q.zeroLevi.maximalCompactHaar) = moment b E hc hadm t ht (d i) v.val
  rw [← hu, moment_apply]
  apply integral_congr_ae
  filter_upwards with k
  rw [← eval_eq b E a he v u hu k.val⁻¹, E.symm_apply_apply]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.InducingMap
