import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylHolomorphic

/-! # Compact tests for refining the inducing representation in a Weyl integral -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive MeasureTheory QuotientIntegration Filter
open scoped _root_.Topology

universe u v b d

private theorem integrate_change {X Y K : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace K] {μ : Measure X} {ξ : Measure Y} {ρ : Measure K}
    [SFinite μ] [SFinite ρ] {φ : K → X → Y} (hp : ∀ k, MeasurePreserving (φ k) μ ξ)
    (f : K → Y → ℂ) (hf : ∀ k, Integrable (f k) ξ)
    (hm : AEStronglyMeasurable (fun p : K × X => f p.1 (φ p.1 p.2)) (ρ.prod μ))
    {a : K → ℝ} {b : Y → ℝ} (ha : Integrable a ρ) (hb : Integrable b ξ)
    (h : ∀ k y, ‖f k y‖ ≤ a k * b y) :
    (∫ k, ∫ y, f k y ∂ξ ∂ρ) = ∫ x, ∫ k, f k (φ k x) ∂ρ ∂μ := by
  have hi : Integrable (fun p : K × X => f p.1 (φ p.1 p.2)) (ρ.prod μ) := by
    refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun k =>
      (hp k).integrable_comp_of_integrable (hf k), ?_⟩
    refine (ha.mul_const (∫ y, b y ∂ξ)).mono' hm.norm.integral_prod_right' ?_
    filter_upwards with k
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hn := (hf k).norm.aestronglyMeasurable
    rw [← (hp k).map_eq] at hn
    rw [← integral_map (hp k).measurable.aemeasurable hn, (hp k).map_eq, ← integral_const_mul]
    exact integral_mono (hf k).norm (hb.const_mul _) (h k)
  rw [← integral_integral_swap (f := fun k x => f k (φ k x)) hi]
  apply integral_congr_ae
  filter_upwards with k
  have ha' := (hf k).aestronglyMeasurable
  rw [← (hp k).map_eq] at ha'
  rw [← integral_map (hp k).measurable.aemeasurable ha', (hp k).map_eq]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q A B : ParabolicPair R} {w : WeylLift P Q} {W : WeylLift A B}

/-- The map of integration quotients for one representative and nested target radicals. -/
structure Projection (w : WeylLift P Q) (W : WeylLift A B) where
  rep : W.rep = w.rep
  push : w.domain → W.domain
  push_mk : ∀ n : radical Q, ∃ v : radical B, (v : G) = (n : G) ∧
    push (Quotient.mk _ n) = Quotient.mk _ v

namespace Projection

variable (p : Projection w W) [MeasurableSpace w.domain] [MeasurableSpace W.domain]
  {μ : Measure w.domain} {ξ : Measure W.domain}

private theorem jacobian_zero (w : WeylLift P Q) :
    ENNReal.ofReal (Real.exp (P.rho (w.split 0) - Q.rho 0)) = 1 := by
  rw [map_zero, map_zero, map_zero, sub_zero, Real.exp_zero, ENNReal.ofReal_one]

private theorem conjugate (hμ : w.MeasureLaw μ) (m : Q.zeroLeviSubgroup) :
    ∃ a : w.domain → w.domain, MeasurePreserving a μ μ ∧
      ∀ n : radical Q, ∃ v : radical Q, (v : G) = (m : G)⁻¹ * (n : G) * (m : G) ∧
        a (Quotient.mk _ n) = Quotient.mk _ v := by
  have conj := hμ.conj m⁻¹ 0
  simp only [Q.coverA_id_zero, mul_one, Subgroup.coe_inv, inv_inv,
    jacobian_zero, one_smul] at conj
  obtain ⟨a, ha, hn, hm⟩ := conj
  exact ⟨a, ⟨ha, hm⟩, hn⟩

private theorem shift (hμ : w.MeasureLaw μ) (hp : MeasurePreserving p.push μ ξ)
    (m : Q.zeroLeviSubgroup) : ∃ φ : w.domain → W.domain, MeasurePreserving φ μ ξ ∧
    ∀ n : radical Q, ∃ n' : radical B, (n' : G) = (m : G)⁻¹ * (n : G) * (m : G) ∧
      φ (Quotient.mk _ n) = Quotient.mk _ n' := by
  obtain ⟨a, ha, hn⟩ := conjugate hμ m
  refine ⟨p.push ∘ a, hp.comp ha, fun n => ?_⟩
  obtain ⟨v, hv, he⟩ := hn n
  obtain ⟨z, hz, he'⟩ := p.push_mk v
  exact ⟨z, hz.trans hv, (congrArg p.push he).trans he'⟩

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {x : A.ComplexDual}
  {J : w.Operator σ ν} {T : W.Operator τ x}
  {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {ρ : Measure K} [SFinite ρ] [SFinite μ] [BorelSpace w.domain] [BorelSpace W.domain]

set_option maxHeartbeats 800000 in
/-- Transfer a compact average of refined section values, tested against a
continuous linear functional on the original Hilbert space. -/
theorem test (hμ : w.MeasureLaw μ) (hp : MeasurePreserving p.push μ ξ)
    (hτ : τ.IsUnitary) (hw : Integrable (W.weight x) ξ)
    (hJ : w.Realizes μ J) (hT : W.Realizes ξ T)
    (m : K → Q.zeroLeviSubgroup) (hm : Continuous m) (hk : ∀ k, (m k : G) ∈ R.maximalCompact)
    (t : K → τ.Space →L[ℂ] ℂ) (ht : Continuous t) (hi : Integrable (fun k => ‖t k‖) ρ)
    (L : σ.Space →L[ℂ] ℂ) {F : P.normalizedInductionSmooth σ ν} {H : A.normalizedInductionSmooth τ x}
    (hF : ∀ g : G, (∫ k, t k (H.val (g * (w.levi (m k) : G))) ∂ρ) = L (F.val g)) (g : G) :
    (∫ k, t k ((T H).val (g * (m k : G))) ∂ρ) = L ((J F).val g) := by
  choose φ hφ hrep using fun k => p.shift hμ hp (m k)
  let f : K → W.domain → ℂ := fun k y => t k (W.kernel H (g * (m k : G)) y)
  have hf (k : K) : Integrable (f k) ξ := (t k).integrable_comp (hT H _).1
  have eq (k : K) (n : radical Q) :
      f k (φ k (Quotient.mk _ n)) =
        t k (H.val (g * (n : G)⁻¹ * w.rep * (w.levi (m k) : G))) := by
    obtain ⟨n', hn', he⟩ := hrep k n
    dsimp only [f]
    rw [he, kernel_mk, hn', p.rep, w.conjM]
    congr 2
    group
  have hc : Continuous (fun z : K × w.domain => f z.1 (φ z.1 z.2)) := by
    apply (IsOpenQuotientMap.id.prodMap
      (leftQuotient_isOpenQuotientMap w.intersection)).isQuotientMap.continuous_iff.mpr
    change Continuous (fun z : K × radical Q => f z.1 (φ z.1 (Quotient.mk _ z.2)))
    simp_rw [eq]
    exact (ht.comp continuous_fst).clm_apply
      ((ParabolicPair.continuous_of_mem_normalizedInductionSmooth H.property).comp
        (((continuous_const.mul (continuous_subtype_val.comp continuous_snd).inv).mul_const _).mul
          (continuous_subtype_val.comp (w.levi.continuous.comp (hm.comp continuous_fst)))))
  let H' := Ind A τ x g⁻¹ H
  have hb (k : K) (y : W.domain) : ‖f k y‖ ≤ ‖t k‖ * ‖W.compactKernel H' y‖ := by
    apply (t k).le_opNorm _ |>.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have he : W.kernel H (g * (m k : G)) y = W.compactKernel H' y ⟨m k, hk k⟩ := by
      induction y using Quotient.inductionOn with
      | h n =>
        change H.val (g * (m k : G) * (n : G)⁻¹ * W.rep) =
          H.val ((g⁻¹)⁻¹ * ((m k : G) * (n : G)⁻¹ * W.rep))
        rw [inv_inv, mul_assoc g, mul_assoc g, mul_assoc]
    rw [he]
    exact (W.compactKernel H' y).norm_coe_le_norm _
  have e (k : K) : t k ((T H).val (g * (m k : G))) = ∫ y, f k y ∂ξ := by
    rw [← (hT H _).2, (t k).integral_comp_comm (hT H _).1]
  simp_rw [e]
  rw [integrate_change hφ f hf hc.aestronglyMeasurable hi
    (W.integrable_compactKernel hτ hw H').norm hb, ← (hJ F g).2,
    ← L.integral_comp_comm (hJ F g).1]
  apply integral_congr_ae
  filter_upwards with z
  induction z using Quotient.inductionOn with
  | h n =>
    simp_rw [eq]
    exact hF _

end Projection
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
