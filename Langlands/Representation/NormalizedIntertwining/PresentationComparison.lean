import Langlands.Representation.NormalizedIntertwining.PresentationImageDescent
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Continuation of identities on the compact chart

Equality of scalar-weighted numerators and inclusion of the numerators in a fixed
target image both extend from a nonempty open set of parameters.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {B B' C : BlockShape N}

namespace RationalFamily

variable {ι : Type} [Fintype ι] {π : Blocks.{uF, uV} T B}
  {π' : Blocks.{uF, uV} T B'} {ρ : Blocks.{uF, uV} T C}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
  {η : (ι → ℂ) → Fin C.length → ℂ}

/-- Evaluating the chart numerator at a fixed input and an algebraic linear functional
gives an entire scalar function of the parameters. -/
theorem analyticOnNhd_chartNumerator (P : RationalFamily π π' θ θ')
    (v : CompactChart T B π) (φ : Module.Dual ℂ (CompactChart T B' π')) :
    AnalyticOnNhd ℂ (fun t => φ (P.chartNumerator (parameterPoint T t) v)) Set.univ := by
  let := T.topology
  obtain ⟨n, b, w, hw⟩ := P.chartNumerator_polynomial v
  have h : (fun t => φ (P.chartNumerator (parameterPoint T t) v)) =
      fun t => ∑ i : Fin n, regularEval T (b i) t * φ (w i) := by
    funext t
    rw [show P.chartNumerator (parameterPoint T t) v =
      ∑ i : Fin n, regularEval T (b i) t • w i from hw ⟨parameterPoint T t, Set.mem_univ _⟩]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [h]
  intro t ht
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((analyticOnNhd_regularEval T (b i)) t ht).mul analyticAt_const

/-- An identity of two scalar-weighted numerators extends from a nonempty open set
when the scalar weights are entire. -/
theorem smul_num_eq_of_isOpen (P Q : RationalFamily π π' θ θ')
    (a b : (ι → ℂ) → ℂ) (ha : AnalyticOnNhd ℂ a Set.univ) (hb : AnalyticOnNhd ℂ b Set.univ)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ t ∈ U, a t • P.num t = b t • Q.num t) :
    ∀ t, a t • P.num t = b t • Q.num t := by
  obtain ⟨t₀, ht₀⟩ := hne
  intro t
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (θ' t)
  change compactRestriction (a t • P.num t f) = compactRestriction (b t • Q.num t f)
  rw [map_smul, map_smul, P.chart, Q.chart]
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro φ
  change φ (a t • P.chartNumerator (parameterPoint T t) (compactRestriction f)) =
    φ (b t • Q.chartNumerator (parameterPoint T t) (compactRestriction f))
  simp only [map_smul, smul_eq_mul]
  have hall := (ha.mul (P.analyticOnNhd_chartNumerator (compactRestriction f) φ)).eq_of_eventuallyEq
    (hb.mul (Q.analyticOnNhd_chartNumerator (compactRestriction f) φ))
    (Filter.eventually_of_mem (hU.mem_nhds ht₀) (fun u hu => by
      let f' := extendParameter f (θ u)
      have hu' := congrArg (fun A : InducedMap T B π (θ u) π' (θ' u) =>
        φ (compactRestriction (A f'))) (h u hu)
      change φ (compactRestriction (a u • P.num u f')) =
        φ (compactRestriction (b u • Q.num u f')) at hu'
      simp only [map_smul, P.chart, Q.chart, f', compactRestriction_extendParameter,
        smul_eq_mul] at hu'
      exact hu'))
  exact congrFun hall t

/-- Membership of the numerators in the image of a target intertwiner extends from a
nonempty open set if the target intertwiners are induced by one compact-chart map. -/
theorem range_num_le_of_isOpen (Q : RationalFamily π ρ θ η)
    (E : ∀ t, InducedMap T B' π' (θ' t) ρ (η t))
    (e : CompactChart T B' π' →ₗ[ℂ] CompactChart T C ρ)
    (he : ∀ t (v : induced T B' π' (θ' t)),
      compactRestriction (E t v) = e (compactRestriction v))
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hQ : ∀ t ∈ U, LinearMap.range (Q.num t).toLinearMap ≤ LinearMap.range (E t).toLinearMap) :
    ∀ t, LinearMap.range (Q.num t).toLinearMap ≤ LinearMap.range (E t).toLinearMap := by
  obtain ⟨t₀, ht₀⟩ := hne
  let S := LinearMap.range (e.comp (compactRestriction (s := θ' t₀)))
  intro t v hv
  obtain ⟨f, rfl⟩ := hv
  change ∃ w, E t w = Q.num t f
  have hmem : Q.chartNumerator (parameterPoint T t) (compactRestriction f) ∈ S := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).mp
    intro φ hφ
    have hφ := (Submodule.mem_dualAnnihilator φ).mp hφ
    have hall := (Q.analyticOnNhd_chartNumerator (compactRestriction f) φ).eq_of_eventuallyEq
      (analyticOnNhd_const (v := (0 : ℂ)))
      (Filter.eventually_of_mem (hU.mem_nhds ht₀) (fun u hu => by
        let f' := extendParameter f (θ u)
        obtain ⟨w, hw⟩ := hQ u hu (LinearMap.mem_range_self (Q.num u).toLinearMap f')
        have hchart := congrArg compactRestriction hw
        change compactRestriction (E u w) = compactRestriction (Q.num u f') at hchart
        rw [he, Q.chart, compactRestriction_extendParameter] at hchart
        exact hφ _ ⟨extendParameter w (θ' t₀), by
          change e (compactRestriction (extendParameter w (θ' t₀))) = _
          rw [compactRestriction_extendParameter, hchart]⟩))
    exact congrFun hall t
  obtain ⟨w₀, hw₀⟩ := hmem
  refine ⟨extendParameter w₀ (θ' t), compactRestriction_injective (η t) ?_⟩
  rw [he, compactRestriction_extendParameter, Q.chart]
  exact hw₀

end RationalFamily

end Langlands.NormalizedIntertwining
