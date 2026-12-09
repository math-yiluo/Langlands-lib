import Langlands.Representation.NormalizedIntertwining.PresentationChamberUniqueness

/-!
# Descent of a normalized family from a convergence chamber

A comparison on regular points of an open set suffices to descend a rational
family to the normalized standard intertwiner. An injective chart map identifies
the desired target with a subspace of the comparison target.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial

universe uF uV

set_option maxHeartbeats 1000000 in
/-- A chamber comparison with the unnormalized integral gives holomorphy and
nonvanishing of the descended normalized operator at a regular nonzero value
of the comparison family. -/
theorem normalizedHolomorphicAt_of_chamberComparison
    {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {B C : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {ρ : Blocks.{uF, max uF uV} F.canonicalTopologicalData C}
    {η : (Fin B.length → ℂ) → Fin C.length → ℂ}
    {P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hL : IsInversionPairFactors F ψ ν σ π L e)
    (hP₀ : IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀)
    (Q : RationalFamily π ρ id η)
    (E : ∀ t, InducedMap F.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) (permutedParameter σ t) ρ (η t))
    (Echart : CompactChart F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)
      →ₗ[ℂ] CompactChart F.canonicalTopologicalData C ρ)
    (hE : ∀ t, Function.Injective (E t))
    (hEchart : ∀ t (v : induced F.canonicalTopologicalData (permutedShape B σ)
      (permutedBlocks σ π) (permutedParameter σ t)),
      compactRestriction (E t v) = Echart (compactRestriction v))
    {U : Set (Fin B.length → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hU₀ : ∀ t ∈ U, P₀.IsRegularAt t ∧
      normalizingNumerator F.canonicalTopologicalData σ L t ≠ 0)
    (hcomp : ∀ t ∈ U, Q.IsRegularAt t →
      normalizingNumerator F.canonicalTopologicalData σ L t • Q.value t =
        normalizingDenominator F.canonicalTopologicalData σ L e t • (E t).comp (P₀.value t))
    {s : Fin B.length → ℂ} (hs : Q.IsRegularAt s) (hQs : Q.value s ≠ 0) :
    IsNormalizedHolomorphicAt F ψ ν σ π s ∧
      ∀ A, IsNormalizedValue F ψ ν σ π s A → A ≠ 0 := by
  let a := normalizingNumerator F.canonicalTopologicalData σ L
  let b := normalizingDenominator F.canonicalTopologicalData σ L e
  let V := U ∩ {t | Q.IsRegularAt t}
  have hQanalytic : AnalyticOnNhd ℂ Q.denAt Set.univ := analyticOnNhd_regularEval _ _
  have hV : IsOpen V := hU.inter
    (isOpen_ne_fun hQanalytic.continuous continuous_const)
  have hVne : V.Nonempty := by
    by_contra hn
    obtain ⟨t₀, ht₀⟩ := hne
    have hzero : Q.denAt = fun _ => 0 :=
      hQanalytic.eq_of_eventuallyEq analyticOnNhd_const
        (Filter.eventually_of_mem (hU.mem_nhds ht₀) (fun u hu => by
          by_contra hQu
          exact hn ⟨u, hu, hQu⟩))
    exact hs (congrFun hzero s)
  have hcomp_num (t : Fin B.length → ℂ) (ht : t ∈ V) :
      (a t * P₀.denAt t) • Q.num t =
        (Q.denAt t * b t) • (E t).comp (P₀.num t) := by
    have hQt : Q.denAt t ≠ 0 := ht.2
    have hP₀t : P₀.denAt t ≠ 0 := (hU₀ t ht.1).1
    have h := congrArg (fun A => (Q.denAt t * P₀.denAt t) • A) (hcomp t ht.1 ht.2)
    have hleft : Q.denAt t * P₀.denAt t * (a t * (Q.denAt t)⁻¹) = a t * P₀.denAt t := by
      calc
        _ = a t * P₀.denAt t * (Q.denAt t * (Q.denAt t)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hQt, mul_one]
    have hright : Q.denAt t * P₀.denAt t * (b t * (P₀.denAt t)⁻¹) = Q.denAt t * b t := by
      calc
        _ = Q.denAt t * b t * (P₀.denAt t * (P₀.denAt t)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hP₀t, mul_one]
    change (Q.denAt t * P₀.denAt t) • (a t • Q.value t) =
      (Q.denAt t * P₀.denAt t) • (b t • (E t).comp (P₀.value t)) at h
    simpa only [RationalFamily.value, Representation.IntertwiningMap.comp_smul,
      smul_smul, hleft, hright] using h
  have hrange := Q.range_num_le_of_isOpen E Echart hEchart hV hVne (fun t ht => by
    intro v hv
    obtain ⟨f, rfl⟩ := hv
    let c := a t * P₀.denAt t
    let d := Q.denAt t * b t
    have hc : c ≠ 0 := mul_ne_zero (hU₀ t ht.1).2 (hU₀ t ht.1).1
    have h := congrArg (fun A => A f) (hcomp_num t ht)
    change c • Q.num t f = d • E t (P₀.num t f) at h
    refine ⟨c⁻¹ • (d • P₀.num t f), ?_⟩
    change E t (c⁻¹ • (d • P₀.num t f)) = Q.num t f
    rw [map_smul, map_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul])
  obtain ⟨R, hden, hnum, hvalue⟩ := Q.exists_imageDescent E Echart hE hEchart hrange
  have hR : IsNormalizedPresentation F ψ ν σ π R := by
    refine ⟨L, e, P₀, hL, hP₀, ?_⟩
    apply R.smul_num_eq_of_isOpen P₀ (fun t => a t * P₀.denAt t) (fun t => R.denAt t * b t)
      ((analyticOnNhd_normalizingNumerator σ L).mul (analyticOnNhd_regularEval _ _))
      ((analyticOnNhd_regularEval _ _).mul (analyticOnNhd_normalizingDenominator σ L e))
      hV hVne
    intro t ht
    have hd : R.denAt t = Q.denAt t := by rw [RationalFamily.denAt, hden]; rfl
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply hE t
    have h := congrArg (fun A => A f) (hcomp_num t ht)
    have hnum_f : E t (R.num t f) = Q.num t f := congrArg (fun A => A f) (hnum t)
    change E t ((a t * P₀.denAt t) • R.num t f) =
      E t ((R.denAt t * b t) • P₀.num t f)
    rw [map_smul, map_smul, hnum_f, hd]
    exact h
  obtain ⟨hRs, hRne⟩ := RationalFamily.isRegularAt_value_ne_zero_of_imageDescent
    (E s) hden (hvalue s) hs hQs
  refine ⟨⟨R, hR, hRs⟩, fun A hA => ?_⟩
  have hvalueR : IsNormalizedValue F ψ ν σ π s (R.value s) := ⟨R, hR, hRs, rfl⟩
  simpa only [hA.unique hvalueR] using hRne

end Langlands.NormalizedIntertwining
