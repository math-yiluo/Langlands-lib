import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairScalarInverse

/-! Injectivity of the boundary value of the four-character expansion. -/

noncomputable section

open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Filter Langlands.Archimedean
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open RealBlockMultiplier RealBlockMultiplierAnalytic
open RealInducedSwapGeneric (source expanded source_le_expanded)
open RealInducedSwapInverse RealInducedSwapShifted

section WeakAnalytic

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Weakly analytic application of a linear family to a vector family of finite range. -/
theorem weaklyAnalyticAt_apply_of_finiteRange
    {f : ℂ → V} {T : ℂ → V →ₗ[ℂ] W}
    (hf : IsWeaklyAnalyticAt f 0)
    (hT : ∀ v, IsWeaklyAnalyticAt (fun z => T z v) 0)
    (S : Submodule ℂ V) [FiniteDimensional ℂ S] (hS : ∀ z, f z ∈ S) :
    IsWeaklyAnalyticAt (fun z => T z (f z)) 0 := by
  intro ℓ
  obtain ⟨Q, hQ⟩ := S.exists_isCompl
  let b := Module.finBasis ℂ S
  let c (i : Fin (Module.finrank ℂ S)) := (b.coord i).comp (S.projectionOnto Q hQ)
  have hrepr (z : ℂ) : ∑ i, c i (f z) • (b i : V) = f z := by
    have hproj : S.projectionOnto Q hQ (f z) = ⟨f z, hS z⟩ :=
      Submodule.projectionOnto_apply_left hQ ⟨f z, hS z⟩
    simpa only [c, LinearMap.comp_apply, hproj, Module.Basis.coord_apply, map_sum, map_smul,
      Submodule.subtype_apply] using congrArg S.subtype (b.sum_repr ⟨f z, hS z⟩)
  have heq : (fun z => ℓ (T z (f z))) =
      (fun z => ∑ i, c i (f z) * ℓ (T z (b i : V))) := by
    funext z
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg (fun v => ℓ (T z v)) (hrepr z).symm
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun i _ => (hf (c i)).mul (hT (b i : V) ℓ)

theorem tendsto_neg_zero_punctured :
    Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  have hn : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hn ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero] using hz

end WeakAnalytic

private abbrev Source (d e : ComplexCharacterData) := KF 4 (source d e)
private abbrev Expanded (d e : ComplexCharacterData) := KF 4 (expanded d e)

/-- A weakly analytic continuation of the generic real four-crossing formula
whose range on each input lies in a fixed finite-dimensional subspace. -/
def IsRealInducedPairGammaContinuation (d e : ComplexCharacterData)
    (T : ℂ → Source d e →ₗ[ℂ] Expanded e d) : Prop :=
  (∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0) ∧
  (∀ f, ∃ S : Submodule ℂ (Expanded e d), FiniteDimensional ℂ S ∧ ∀ z, T z f ∈ S) ∧
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ hg : IsGenericShift d e z,
    T z = realInducedPairGammaScalar d e z • rawMap d e (genericFourCrossings hg)

theorem exists_realInducedPairGammaContinuation (d e : ComplexCharacterData)
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re) :
    ∃ T, IsRealInducedPairGammaContinuation d e T :=
  real_inducedPair_normalized_fourCrossings_analytic d e hp hq hz

/-- The boundary continuation of the real four-crossing map is injective at
zero real relative central exponent. -/
theorem IsRealInducedPairGammaContinuation.injective_at_wall
    {d e : ComplexCharacterData} {T : ℂ → Source d e →ₗ[ℂ] Expanded e d}
    (hT : IsRealInducedPairGammaContinuation d e T)
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : (d.exponent - e.exponent).re = 0) : Function.Injective (T 0) := by
  have hz' : 0 ≤ (e.exponent - d.exponent).re := by
    rw [← neg_sub, Complex.neg_re, hz, neg_zero]
  obtain ⟨U, hU, _, hUeq⟩ := exists_realInducedPairGammaContinuation e d hq hp hz'
  obtain ⟨a, ha, ha₀, haeq⟩ := realInducedPairGammaScalar_opposite_analytic d e hp hq hz
  let j := Submodule.inclusion (source_le_expanded d e)
  let i := Submodule.inclusion (source_le_expanded e d)
  obtain ⟨R, hR⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  have hRapply (w : Source e d) : R (i w) = w :=
    LinearMap.congr_fun hR w
  have hraw (z : ℂ) (hg : IsGenericShift d e z) (f : Source d e) :
      rawMap e d (genericFourCrossings hg.reverse) (R (rawMap d e (genericFourCrossings hg) f)) =
        j f := by
    have hi : rawMap d e (genericFourCrossings hg) f =
        i (shiftedMap d e (genericFourCrossings hg) f) := rfl
    rw [hi, hRapply]
    change j (shiftedMap e d (genericFourCrossings hg.reverse)
      (shiftedMap d e (genericFourCrossings hg) f)) = j f
    rw [shiftedMap_leftInverse _ _ (genericFourCrossings_areInverse hg) f]
  have hprod (f : Source d e) : U 0 (R (T 0 f)) = a 0 • j f := by
    have hgeneric : ∀ᶠ z in 𝓝[≠] (0 : ℂ), U (-z) (R (T z f)) = a z • j f := by
      filter_upwards [hT.2.2, tendsto_neg_zero_punctured.eventually hUeq, self_mem_nhdsWithin]
        with z ⟨hg, hTz⟩ ⟨_, hUz⟩ hz₀
      simp only [hTz, hUz, LinearMap.smul_apply, map_smul, smul_smul]
      rw [hraw z hg f, haeq z hz₀]
    obtain ⟨S, hdim, hS⟩ := hT.2.1 f
    let : FiniteDimensional ℂ S := hdim
    have houter (w : Expanded e d) : IsWeaklyAnalyticAt (fun z => U (-z) (R w)) 0 := by
      intro ℓ
      have h : AnalyticAt ℂ (fun z => ℓ (U z (R w))) (-0) := by simpa using hU (R w) ℓ
      exact h.comp analyticAt_id.neg
    have hinner := weaklyAnalyticAt_apply_of_finiteRange (hT.1 f)
      (T := fun z => (U (-z)).comp R) houter S hS
    apply Module.eval_apply_injective ℂ
    ext ℓ
    change ℓ (U 0 (R (T 0 f))) = ℓ (a 0 • j f)
    have hleft := (hinner ℓ).continuousAt.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
    have hright : ContinuousAt (fun z => ℓ (a z • j f)) 0 := by
      simpa only [map_smul, smul_eq_mul] using ha.continuousAt.mul_const (ℓ (j f))
    simpa only [LinearMap.comp_apply, neg_zero] using
      tendsto_nhds_unique_of_eventuallyEq hleft hright.continuousWithinAt
        (hgeneric.mono fun z h => congrArg ℓ h)
  intro f g hfg
  apply Submodule.inclusion_injective (source_le_expanded d e)
  apply smul_right_injective _ ha₀
  change a 0 • j f = a 0 • j g
  rw [← hprod f, ← hprod g, hfg]

end Langlands.NormalizedIntertwining.Archimedean
