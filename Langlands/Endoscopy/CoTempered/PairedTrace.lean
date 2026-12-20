import Langlands.Endoscopy.CoTempered.PairedExtension
import Langlands.LinearAlgebra.FiniteRankTensorTrace
import Langlands.LinearAlgebra.FiniteRankTraceExact
import Langlands.BaseChange.TwistedCharacter.LinearIndependence

/-! # Binary Levi traces and translation of the residual test -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairedExtension
open Langlands.Endoscopy.Classification HarmonicAnalysis MeasureTheory BaseChange
open Induction.BinaryTensor
open scoped TensorProduct Classical

universe g r

variable {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem trace_tensor (T : finiteRankEnd (V ⊗[ℂ] W)) (U : finiteRankEnd V)
    (D : finiteRankEnd W) (h : T.val = TensorProduct.map U.val D.val) :
    FiniteRankEnd.trace T = FiniteRankEnd.trace U * FiniteRankEnd.trace D := by
  rw [FiniteRankEnd.trace_eq_of_factorization T
    (TensorProduct.map U.val.rangeRestrict D.val.rangeRestrict)
    (TensorProduct.map U.val.range.subtype D.val.range.subtype) (by
      rw [h, ← TensorProduct.map_comp]
      rfl), ← TensorProduct.map_comp, LinearMap.trace_tensorProduct']
  rfl

variable (X H : LocalGroup.{g}) [SecondCountableTopology X.X] [SecondCountableTopology H.X]
    (π : Representation ℂ X.X V) (ρ : Representation ℂ H.X W)

omit [SecondCountableTopology X.X] in
private theorem action_tensor (hp : IsSmooth π) (hr : IsSmooth ρ)
    (hm : IsSmooth (external π ρ)) (f : SchwartzBruhat X.X) (h : SchwartzBruhat H.X)
    (v : V) (w : W) :
    Hecke.integratedAction (X.haar.prod H.haar) (external π ρ) hm
        (SchwartzBruhat.tensor f h) (v ⊗ₜ[ℂ] w) =
      (Hecke.integratedAction X.haar π hp f v) ⊗ₜ[ℂ]
        (Hecke.integratedAction H.haar ρ hr h w) := by
  let s := Hecke.actionIntegrand π hp f v
  let t := Hecke.actionIntegrand ρ hr h w
  let F (j : V × W) := (s ⁻¹' {j.1}) ×ˢ (t ⁻¹' {j.2})
  rw [Hecke.integratedAction_eq_sum_of_presentation (X.haar.prod H.haar) _ _ _ _
      (s.range ×ˢ t.range) F (fun j => j.1 ⊗ₜ[ℂ] j.2)
      (fun j _ => (s.measurableSet_fiber j.1).prod (t.measurableSet_fiber j.2))
      (fun j _ hj => by
        have hl : j.1 ≠ 0 := fun he => hj (by rw [he, TensorProduct.zero_tmul])
        have hr' : j.2 ≠ 0 := fun he => hj (by rw [he, TensorProduct.tmul_zero])
        unfold F
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top
          ((Hecke.actionIntegrand_finMeasSupp X.haar π hp f v).meas_preimage_singleton_ne_zero hl)
          ((Hecke.actionIntegrand_finMeasSupp H.haar ρ hr h w).meas_preimage_singleton_ne_zero hr'))
      (fun ⟨x,y⟩ => by
        rw [Finset.sum_eq_single (s x, t y)]
        · have hx : (x,y) ∈ F (s x, t y) := ⟨rfl,rfl⟩
          rw [Set.indicator_of_mem hx, SchwartzBruhat.tensor_apply, external_tmul]
          exact (TensorProduct.smul_tmul_smul (f x) (h y) (π x v) (ρ y w)).symm
        · intro j _ hj
          apply Set.indicator_of_notMem
          intro hx
          exact hj (Prod.ext (Eq.symm hx.1) (Eq.symm hx.2))
        · intro hn
          exact (hn (Finset.mem_product.mpr ⟨s.mem_range_self x, t.mem_range_self y⟩)).elim)]
  change _ = (∑ i ∈ s.range, ((X.haar (s ⁻¹' {i})).toReal : ℂ) • i) ⊗ₜ[ℂ]
    (∑ j ∈ t.range, ((H.haar (t ⁻¹' {j})).toReal : ℂ) • j)
  rw [TensorProduct.sum_tmul]
  simp only [Finset.sum_product, F, Measure.prod_prod, ENNReal.toReal_mul, Complex.ofReal_mul,
    TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]

omit [SecondCountableTopology X.X] in
theorem twisted_tensor (hp : IsAdmissible π) (hr : IsAdmissible ρ)
    (hm : IsAdmissible (external π ρ)) (A : Module.End ℂ V) (B : Module.End ℂ W)
    (f : SchwartzBruhat X.X) (h : SchwartzBruhat H.X) :
    twistedDistribution (X.haar.prod H.haar) (external π ρ) hm (TensorProduct.map A B)
        (SchwartzBruhat.tensor f h) =
      twistedDistribution X.haar π hp A f * twistedDistribution H.haar ρ hr B h := by
  rw [twistedDistribution_apply, twistedDistribution_apply, twistedDistribution_apply]
  apply trace_tensor
  apply TensorProduct.ext'
  intro v w
  exact action_tensor X H π ρ hp.1 hr.1 hm.1 f h (A v) (B w)

omit [SecondCountableTopology H.X] in
theorem twisted_translate (hr : IsAdmissible ρ) (ε : H.X) (h : SchwartzBruhat H.X) :
    twistedDistribution H.haar ρ hr (ρ ε) (Hecke.TestFunction.leftTranslate ε⁻¹ h) =
      Character.distribution H.haar ρ hr h := by
  let T := Character.finiteRankIntegratedAction H.haar ρ hr h
  have he := FiniteRankEnd.trace_comp_of_hasNoetherianRange (T.val ∘ₗ ρ ε)
    (T.property.comp_right _) (ρ ε⁻¹)
  rw [twistedDistribution_apply]
  refine Eq.trans ?_ (he.trans ?_)
  · apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    exact LinearMap.ext fun v =>
      Hecke.integratedAction_leftTranslate H.haar ρ hr.1 ε⁻¹ h (ρ ε v)
  · change _ = FiniteRankEnd.trace T
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    change (T.val ∘ₗ ρ ε) ∘ₗ ρ ε⁻¹ = T.val
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp (ρ ε) (ρ ε⁻¹),
      ← map_mul, mul_inv_cancel, map_one]
    rfl

omit [SecondCountableTopology X.X] in
theorem gl_test (gl : LocalGroup.Irr.{g,r} X) (θ : MulAut X.X)
    (hθ : Continuous θ) (hsq : Function.Involutive θ)
    (U : X.model gl ≃ₗ[ℂ] X.model gl)
    (hu : ∀ g v, U ((X.model gl).representation g v) =
      (X.model gl).representation (θ g) (U v)) :
    ∃ f, twistedDistribution X.haar (X.model gl).representation gl.property U.toLinearMap f = 1 := by
  obtain ⟨f, hf⟩ := exists_twistedDistribution_test_values X.haar θ
    (exists_compact_openSubgroup_symm_mem θ hθ 2 (by decide) (fun g => hsq g))
    (V := fun _ : Unit => X.model gl) (fun _ => (X.model gl).representation)
    (fun _ => gl.property) (fun _ => gl.val.exists_eq.choose_spec.1)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun _ => U.toLinearMap) (fun _ g => LinearMap.ext (hu g))
    (fun _ => U.injective) (fun _ => 1)
  exact ⟨f, hf ()⟩

omit [SecondCountableTopology H.X] in
theorem separate_test {ι : Type*} [Fintype ι] (c : ι → LocalGroup.Irr.{g,r} H)
    (hc : Function.Injective c) (d : ι → ℂ) :
    ∃ h, ∀ i, H.theta (c i) h = d i := by
  have hn : Pairwise fun i j =>
      ¬ Nonempty ((H.model (c i)).representation.Equiv (H.model (c j)).representation) := by
    intro i j hij he
    apply hij
    apply hc
    apply Subtype.ext
    obtain ⟨hi, ei⟩ := (c i).val.exists_eq.choose_spec
    obtain ⟨hj, ej⟩ := (c j).val.exists_eq.choose_spec
    exact ei.symm.trans (((SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hi hj).mpr he).trans ej)
  obtain ⟨h, hh⟩ := exists_twistedDistribution_test_values H.haar (MulEquiv.refl H.X)
    (exists_compact_openSubgroup_symm_mem _ continuous_id 1 (by decide) (fun _ => rfl))
    (V := fun i => H.model (c i)) (fun i => (H.model (c i)).representation)
    (fun i => (c i).property) (fun i => (c i).val.exists_eq.choose_spec.1) hn
    (fun _ => 1) (fun _ _ => rfl) (fun _ => Function.injective_id) d
  simp only [twistedDistribution_one] at hh
  exact ⟨h, hh⟩

end Langlands.Endoscopy.CoTempered.PairedExtension
