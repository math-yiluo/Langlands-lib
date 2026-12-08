import Langlands.Analysis.SeveralComplex.EntireHyperplaneCancellation
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactNumeratorDivision
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDescent
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientRange

/-! # Cancellation of the quotient denominator from local image equality -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Filter Set _root_.Topology
open Langlands.GeneralLinear Langlands.Archimedean Langlands.Analysis.SeveralComplex

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

private theorem exists_entire_division_of_eventually_vanishes
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {ℓ : X →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) (s : X) {f : X → ℂ}
    (hf : Differentiable ℂ f) (h : ∀ᶠ t in 𝓝 s, ℓ t = ℓ s → f t = 0) :
    ∃ q : X → ℂ, Differentiable ℂ q ∧ ∀ t, (ℓ t - ℓ s) * q t = f t := by
  let T := ℓ.ker
  let e (v : T) : X := s + (v : X)
  have he : Differentiable ℂ e := T.subtypeL.differentiable.const_add s
  have he₀ : e 0 = s := by simp [e]
  have heℓ (v : T) : ℓ (e v) = ℓ s := by
    have hv : ℓ v = 0 := v.property
    simp [e, hv]
  have hTend : Tendsto e (𝓝 (0 : T)) (𝓝 s) :=
    he₀ ▸ he.continuous.tendsto 0
  have hloc : (fun v => f (e v)) =ᶠ[𝓝 (0 : T)] 0 :=
    (hTend.eventually h).mono fun v hv => hv (heℓ v)
  have hT := eq_zero_of_eventuallyEq_zero (hf.comp he) hloc
  have hzero (t : X) (_ : t ∈ univ) (ht : ℓ t = ℓ s) : f t = 0 := by
    let v : T := ⟨t - s, by change ℓ (t - s) = 0; simp [ht]⟩
    have hv : e v = t := by simp [e, v]
    have h' : f (e v) = 0 := congrFun hT v
    rwa [hv] at h'
  obtain ⟨u, hu⟩ : ∃ u, ℓ u ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  let v := (ℓ u)⁻¹ • u
  have hv : ℓ v = 1 := by simp [v, hu, smul_eq_mul]
  exact ⟨affineHyperplaneQuotient ℓ (ℓ s) v f,
    differentiableOn_univ.mp
      (differentiableOn_affineHyperplaneQuotient isOpen_univ hv hf.differentiableOn hzero),
    fun t => smul_affineHyperplaneQuotient hzero v (mem_univ t)⟩

section Quotient

variable {F : Type} [RCLike F] {N : ℕ} {ι : Type} [Fintype ι]
  {B₀ BJ BW BV : BlockShape N} {π₀ : Blocks F B₀} {πJ : Blocks F BJ}
  {πW : Blocks F BW} {πV : Blocks F BV}
  {θ₀ : (ι → ℂ) → Fin B₀.length → ℂ} {θJ : (ι → ℂ) → Fin BJ.length → ℂ}
  {θW : (ι → ℂ) → Fin BW.length → ℂ} {θV : (ι → ℂ) → Fin BV.length → ℂ}

private theorem chartNumerator_transport
    {B C : BlockShape N} {π : Blocks F B} {ρ : Blocks F C}
    {θ : (ι → ℂ) → Fin B.length → ℂ} {ψ : (ι → ℂ) → Fin C.length → ℂ}
    (P : MeromorphicFamily π ρ θ ψ) (t : ι → ℂ) (f : inducedKFinite π 0) :
    compactRestriction ((P.num t).1 (changeExponents B π 0 (θ t) f)) =
      P.chartNumerator t (compactRestriction f) := by
  rw [P.chart, compactRestriction_changeExponents]

private theorem differentiable_chartNumerator_comp_lift
    (P₃ : MeromorphicFamily π₀ πW θ₀ θW) (P : MeromorphicFamily πJ πV θJ θV)
    (hadmW : ∀ i, IsAdmissibleGKModule (πW i).gkRep)
    (R : CompactChart F BW →ₗ[ℂ] inducedKFinite πJ 0)
    (f : inducedKFinite π₀ 0) (k : unitaryCompact F N) (m : BV.Levi F) :
    Differentiable ℂ (fun t => P.chartNumerator t
      (compactRestriction (R (P₃.chartNumerator t (compactRestriction f)))) k m) := by
  obtain ⟨κ, _, u, v, D, _, hD⟩ := P₃.exists_chartNumerator_expansion hadmW f
  have h (t : ι → ℂ) : P.chartNumerator t
      (compactRestriction (R (P₃.chartNumerator t (compactRestriction f)))) k m =
      ∑ j, P₃.chartNumerator t (compactRestriction f) (u j) (v j) *
        P.chartNumerator t (compactRestriction (R (D j))) k m := by
    conv_lhs => rw [hD t]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [funext h]
  exact Differentiable.fun_sum fun j _ =>
    (P₃.chartNumerator_differentiable _ (u j) (v j)).mul
      (P.chartNumerator_differentiable _ k m)

private theorem exists_dividedNumerator_of_locally_surjective
    (P₃ : MeromorphicFamily π₀ πW θ₀ θW) (P₅ : MeromorphicFamily π₀ πV θ₀ θV)
    (hadmW : ∀ i, IsAdmissibleGKModule (πW i).gkRep)
    (hadmV : ∀ i, IsAdmissibleGKModule (πV i).gkRep)
    (hθJ : Continuous θJ) (hθV : Continuous θV)
    (R : CompactChart F BW →ₗ[ℂ] inducedKFinite πJ 0) {s : ι → ℂ}
    (hsurj : ∀ᶠ t in 𝓝 s, Function.Surjective fun f : inducedKFinite π₀ 0 =>
      R (P₃.chartNumerator t (compactRestriction f))) (h₅s : P₅.den s ≠ 0)
    (L : List ((ι → ℂ) →L[ℂ] ℂ)) (hL : ∀ ℓ ∈ L, ℓ ≠ 0)
    (d : (ι → ℂ) → ℂ) (hd : Differentiable ℂ d) (hds : d s ≠ 0)
    (P : MeromorphicFamily πJ πV θJ θV)
    (hden : ∀ t, P.den t = hyperplaneProduct L s t * d t)
    (hcomp : ∀ (t : ι → ℂ) (f : inducedKFinite π₀ 0) k m,
      P₅.den t * P.chartNumerator t
        (compactRestriction (R (P₃.chartNumerator t (compactRestriction f)))) k m =
      (P₃.den t * P.den t) * P₅.chartNumerator t (compactRestriction f) k m) :
    ∃ Q : MeromorphicFamily πJ πV θJ θV, Q.den = d ∧
      ∀ t, hyperplaneProduct L s t • Q.num t = P.num t := by
  induction L generalizing P with
  | nil => exact ⟨P, funext fun t => by simpa [hyperplaneProduct] using hden t,
      fun t => by simp [hyperplaneProduct]⟩
  | cons ℓ L ih =>
    have hℓ := hL ℓ (by simp)
    have hL' : ∀ j ∈ L, j ≠ 0 := fun j hj => hL j (List.mem_cons_of_mem _ hj)
    let b (t : ι → ℂ) := ℓ t - ℓ s
    have hbne : b ≠ 0 := by
      intro hz
      have hs' : ℓ s = 0 := by simpa [b] using congrFun hz 0
      exact hℓ (ContinuousLinearMap.ext fun t => by simpa [b, hs'] using congrFun hz t)
    have hb := dense_ne_zero (ℓ.differentiable.sub_const (ℓ s)) hbne
    let r (t : ι → ℂ) := hyperplaneProduct L s t * d t
    have hr : Differentiable ℂ r := (differentiable_hyperplaneProduct L s).mul hd
    have hrne : ∃ t, r t ≠ 0 := by
      obtain ⟨t, hLt, hdt⟩ :=
        (dense_ne_zero (differentiable_hyperplaneProduct L s)
          (hyperplaneProduct_ne_zero L s hL')).exists_mem_open
            (isOpen_ne_fun hd.continuous continuous_const) ⟨s, hds⟩
      exact ⟨t, mul_ne_zero hLt hdt⟩
    have hdiv (f : inducedKFinite πJ 0) (k : unitaryCompact F N) (m : BV.Levi F) :=
      exists_entire_division_of_eventually_vanishes hℓ s
        (P.chartNumerator_differentiable (compactRestriction f) k m) (by
          filter_upwards [hsurj,
            (isOpen_ne_fun P₅.den_differentiable.continuous continuous_const).eventually_mem h₅s]
            with t hst h₅t ht
          obtain ⟨g, hg⟩ := hst f
          change R (P₃.chartNumerator t (compactRestriction g)) = f at hg
          have h := hcomp t g k m
          rw [hg, hden, hyperplaneProduct, List.map_cons, List.prod_cons, ht] at h
          simp only [sub_self, zero_mul, mul_zero] at h
          exact (mul_eq_zero.mp h).resolve_left h₅t)
    obtain ⟨V, hVden, hVnum⟩ :=
      P.exists_dividedNumerator hadmV hθJ hθV b r hb hr hrne hdiv
    have hchart (t : ι → ℂ) (f : inducedKFinite πJ 0) (k : unitaryCompact F N) (m : BV.Levi F) :
        b t * V.chartNumerator t (compactRestriction f) k m =
          P.chartNumerator t (compactRestriction f) k m := by
      have h := congrArg (fun M : InducedMap πJ (θJ t) πV (θV t) =>
        compactRestriction (M.1 (changeExponents BJ πJ 0 (θJ t) f)) k m) (hVnum t)
      simpa only [SetLike.val_smul, LinearMap.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul,
        chartNumerator_transport] using h
    have hVcomp (t : ι → ℂ) (f : inducedKFinite π₀ 0) (k : unitaryCompact F N) (m : BV.Levi F) :
        P₅.den t * V.chartNumerator t
          (compactRestriction (R (P₃.chartNumerator t (compactRestriction f)))) k m =
        (P₃.den t * V.den t) * P₅.chartNumerator t (compactRestriction f) k m := by
      have hleft := (P₅.den_differentiable.mul
        (differentiable_chartNumerator_comp_lift P₃ V hadmW R f k m)).continuous
      have hright := ((P₃.den_differentiable.mul V.den_differentiable).mul
        (P₅.chartNumerator_differentiable (compactRestriction f) k m)).continuous
      refine congrFun (hleft.ext_on hb hright fun u hu => mul_left_cancel₀ hu ?_) t
      simp only [Pi.mul_apply]
      rw [mul_left_comm (b u) (P₅.den u), hchart, hcomp, hden, hVden]
      simp only [r, hyperplaneProduct, List.map_cons, List.prod_cons]
      ring
    obtain ⟨Q, hQ, hQnum⟩ := ih hL' V (fun t => congrFun hVden t) hVcomp
    refine ⟨Q, hQ, fun t => ?_⟩
    change (b t * hyperplaneProduct L s t) • Q.num t = P.num t
    rw [← smul_smul, hQnum, hVnum]

/-- Local equality of the image of the fine numerator and the embedded segment
induction allows the polar hyperplanes of the precomposed denominator to be
removed one at a time. -/
theorem exists_regularPrecompFixedChart_of_locally_equal_range
    (P₃ : MeromorphicFamily π₀ πW θ₀ θW) (P₅ : MeromorphicFamily π₀ πV θ₀ θV)
    (P₆ : MeromorphicFamily πW πV θW θV)
    (E : ∀ t, InducedMap πJ (θJ t) πW (θW t))
    (e : CompactChart F BJ →ₗ[ℂ] CompactChart F BW)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hinj : ∀ t, Function.Injective (E t).1)
    {s : ι → ℂ}
    (hrange : ∀ᶠ t in 𝓝 s, LinearMap.range (P₃.num t).1 = LinearMap.range (E t).1)
    (hcomp : ∀ t f, P₅.den t • (P₆.num t).1 ((P₃.num t).1 f) =
      (P₃.den t * P₆.den t) • (P₅.num t).1 f)
    (h₅s : P₅.den s ≠ 0)
    (L : List ((ι → ℂ) →L[ℂ] ℂ)) (hL : ∀ ℓ ∈ L, ℓ ≠ 0)
    (d : (ι → ℂ) → ℂ) (hd : Differentiable ℂ d) (hds : d s ≠ 0)
    (hfactor : ∀ t, P₆.den t = hyperplaneProduct L s t * d t)
    (hθJ : Continuous θJ) (hθV : Continuous θV)
    (hadmW : ∀ i, IsAdmissibleGKModule (πW i).gkRep)
    (hadmV : ∀ i, IsAdmissibleGKModule (πV i).gkRep) :
    ∃ Q : MeromorphicFamily πJ πV θJ θV, Q.IsRegularAt s ∧
      ∀ t f, P₆.den t • (Q.num t).1 f = Q.den t • (P₆.num t).1 ((E t).1 f) := by
  let c : inducedKFinite πJ 0 →ₗ[ℂ] CompactChart F BW := e.comp compactRestriction
  have hc : Function.Injective c := by
    intro f g h
    have h' : (E s).1 (changeExponents BJ πJ 0 (θJ s) f) =
        (E s).1 (changeExponents BJ πJ 0 (θJ s) g) := by
      apply compactRestriction_injective (θW s)
      simp only [he, compactRestriction_changeExponents]
      exact h
    simpa only [changeExponents_trans_apply, changeExponents_self_apply] using
      congrArg (changeExponents BJ πJ (θJ s) 0) (hinj s h')
  obtain ⟨R, hR⟩ := c.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hc)
  have hRc (f : inducedKFinite πJ 0) : R (c f) = f := LinearMap.congr_fun hR f
  let A (t : ι → ℂ) (f : inducedKFinite π₀ 0) := R (P₃.chartNumerator t (compactRestriction f))
  have hrangeGlobal := P₃.range_le_of_eventually_range_le hadmW E e he
    (hrange.mono fun _ h => le_of_eq h)
  have hA (t : ι → ℂ) (f : inducedKFinite π₀ 0) :
      (E t).1 (changeExponents BJ πJ 0 (θJ t) (A t f)) =
        (P₃.num t).1 (changeExponents B₀ π₀ 0 (θ₀ t) f) := by
    obtain ⟨z, hz⟩ := hrangeGlobal t (LinearMap.mem_range_self (P₃.num t).1
      (changeExponents B₀ π₀ 0 (θ₀ t) f))
    have hchart : c (changeExponents BJ πJ (θJ t) 0 z) =
        P₃.chartNumerator t (compactRestriction f) := by
      change e (compactRestriction (changeExponents BJ πJ (θJ t) 0 z)) = _
      rw [compactRestriction_changeExponents, ← he, hz, chartNumerator_transport]
    have hAz : A t f = changeExponents BJ πJ (θJ t) 0 z := by
      dsimp only [A]
      rw [← hchart, hRc]
    rw [hAz, changeExponents_trans_apply, changeExponents_self_apply, hz]
  have hsurj : ∀ᶠ t in 𝓝 s, Function.Surjective (A t) := by
    filter_upwards [hrange] with t ht f
    obtain ⟨g, hg⟩ := ht.symm ▸ LinearMap.mem_range_self (E t).1
      (changeExponents BJ πJ 0 (θJ t) f)
    refine ⟨changeExponents B₀ π₀ (θ₀ t) 0 g, ?_⟩
    have hh := hA t (changeExponents B₀ π₀ (θ₀ t) 0 g)
    rw [changeExponents_trans_apply, changeExponents_self_apply, hg] at hh
    simpa only [changeExponents_trans_apply, changeExponents_self_apply] using
      congrArg (changeExponents BJ πJ (θJ t) 0) (hinj t hh)
  let P := P₆.precompFixedChart E e he
  have hcomp' (t : ι → ℂ) (f : inducedKFinite π₀ 0) (k : unitaryCompact F N) (m : BV.Levi F) :
      P₅.den t * P.chartNumerator t (compactRestriction (A t f)) k m =
      (P₃.den t * P.den t) * P₅.chartNumerator t (compactRestriction f) k m := by
    have h := hcomp t (changeExponents B₀ π₀ 0 (θ₀ t) f)
    rw [← hA] at h
    have hh := congrArg (fun v : inducedKFinite πV (θV t) => compactRestriction v k m) h
    simpa only [P, MeromorphicFamily.precompFixedChart, map_smul, Pi.smul_apply, smul_eq_mul,
      chartNumerator_transport, P₆.chart, he, compactRestriction_changeExponents,
      LinearMap.comp_apply] using hh
  obtain ⟨Q, hQ, hQnum⟩ := exists_dividedNumerator_of_locally_surjective P₃ P₅ hadmW hadmV
    hθJ hθV R hsurj h₅s L hL d hd hds P hfactor hcomp'
  refine ⟨Q, ?_, fun t f => ?_⟩
  · change Q.den s ≠ 0
    rwa [hQ]
  · have h := LinearMap.congr_fun (congrArg Subtype.val (hQnum t)) f
    change hyperplaneProduct L s t • (Q.num t).1 f = (P₆.num t).1 ((E t).1 f) at h
    rw [hfactor, hQ, mul_comm, ← smul_smul, h]

end Quotient

end Langlands.NormalizedIntertwining.Archimedean
