import Langlands.Endoscopy.GenericIntertwining.BlockLimit
import Langlands.Representation.NormalizedIntertwining.CocycleWhittakerContinuation

/-! # Evaluating rational block families against varying functionals -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining

universe u v

variable {m : ℕ} (d : Fin m → ℂ) {S : Set ℂ}

theorem analyticAt_parameter (z : ℂ) : AnalyticAt ℂ (parameter d) z := by
  exact analyticAt_pi_iff.mpr (fun _ => analyticAt_const.mul analyticAt_id)

/-- A functional analytic on constant vectors is analytic on any finite
linear combination with entire parameter-dependent coefficients. -/
theorem analyticOnNhd_of_entireFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    {g : (Fin m → ℂ) → V} (hg : IsEntireFamily g) (L : ℂ → Module.Dual ℂ V)
    (hL : ∀ v, AnalyticOnNhd ℂ (fun z => L z v) S) :
    AnalyticOnNhd ℂ (fun z => L z (g (parameter d z))) S := by
  obtain ⟨n, c, w, hc, hw⟩ := hg
  have ha (i : Fin n) (_ : i ∈ Finset.univ) :
      AnalyticOnNhd ℂ (fun z => c i (parameter d z) * L z (w i)) S := by
    intro z hz
    exact ((hc i _ (Set.mem_univ _)).comp (analyticAt_parameter d z)).mul (hL (w i) z hz)
  convert Finset.analyticOnNhd_sum Finset.univ ha using 1
  funext z
  rw [hw, map_sum, Finset.sum_apply]
  simp only [map_smul, smul_eq_mul]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {T : F.TopologicalData}
    {N : ℕ} {B C : BlockShape N} {ρ : Blocks.{u,v} T B} {η : Blocks.{u,v} T C}
    {θ : (Fin m → ℂ) → Fin B.length → ℂ} {θ' : (Fin m → ℂ) → Fin C.length → ℂ}

/-- Evaluation on the line is meromorphic and is analytic at every regular
parameter of the presentation. Only the target functional on flat sections
must be analytic. The two parameter maps need not be linear. -/
def RegularEvaluation (P : RationalFamily ρ η θ θ') (S : Set ℂ) (a : ℂ → ℂ) : Prop :=
  MeromorphicOn a S ∧ ∀ z ∈ S, P.IsRegularAt (parameter d z) → AnalyticAt ℂ a z

set_option maxHeartbeats 1000000 in
/-- Transport the family of numerators to the fixed compact picture before
applying the finite expansion. -/
theorem regularEvaluation_of_flat (P : RationalFamily ρ η θ θ')
    (f : ∀ z, induced T B ρ (θ (parameter d z)))
    (hf : ∀ z, compactRestriction (f z) = compactRestriction (f 0))
    (L : ∀ z, induced T C η (θ' (parameter d z)) →ₗ[ℂ] ℂ)
    (hL : ∀ v : induced T C η 0, AnalyticOnNhd ℂ
      (fun z => L z (extendParameterEquiv η 0 (θ' (parameter d z)) v)) S) :
    RegularEvaluation d P S (fun z => L z (P.value (parameter d z) (f z))) := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective
    (compactRestriction (π := η) (s := 0))
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0))
  let g (t : Fin m → ℂ) := r (P.chartNumerator (parameterPoint T t) (compactRestriction (f 0)))
  have hg : IsEntireFamily g := (P.isEntireFamily_chartNumerator (compactRestriction (f 0))).map r
  let e (z : ℂ) := extendParameterEquiv η 0 (θ' (parameter d z))
  have he (z : ℂ) : g (parameter d z) = (e z).symm (P.num (parameter d z) (f z)) := by
    let u := (e z).symm (P.num (parameter d z) (f z))
    have hu : compactRestriction u =
        P.chartNumerator (parameterPoint T (parameter d z)) (compactRestriction (f 0)) := by
      rw [← hf z, ← P.chart]
      exact compactRestriction_extendParameterEquiv _ _ _
    exact (congrArg r hu.symm).trans (DFunLike.congr_fun hr u)
  have ha : AnalyticOnNhd ℂ (fun z => L z (P.num (parameter d z) (f z))) S := by
    convert analyticOnNhd_of_entireFamily d hg (fun z => (L z).comp (e z).toLinearMap) hL using 1
    funext z
    change _ = L z (e z (g (parameter d z)))
    rw [he, LinearEquiv.apply_symm_apply]
  have hd (z : ℂ) : AnalyticAt ℂ (fun t => P.denAt (parameter d t)) z :=
    (isEntire_regularEval T P.den _ (Set.mem_univ _)).comp (analyticAt_parameter d z)
  have hv : (fun z => L z (P.value (parameter d z) (f z))) =
      fun z => (P.denAt (parameter d z))⁻¹ * L z (P.num (parameter d z) (f z)) := by
    funext z
    simp only [RationalFamily.value, Representation.IntertwiningMap.smul_apply, map_smul, smul_eq_mul]
  rw [hv]
  exact ⟨fun z hz => (hd z).meromorphicAt.inv.mul (ha z hz).meromorphicAt,
    fun z hz h => ((hd z).inv h).mul (ha z hz)⟩

end Langlands.Endoscopy.GenericIntertwining.BlockLine
