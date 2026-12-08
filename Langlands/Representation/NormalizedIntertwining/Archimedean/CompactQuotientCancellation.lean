import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDescent
import Langlands.Analysis.SeveralComplex.EntireHyperplaneCancellation
import Langlands.Global.ArchimedeanCompact
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactNumeratorDivision
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactQuotientRightInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity

/-!
# Cancellation for an intertwiner on the image of a compact-picture inclusion

An entire lift on each compact multiplicity space gives the scalar
identities needed to cancel the hyperplanes of the denominator through
the chosen parameter.
-/

noncomputable section

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Analysis.SeveralComplex
open scoped BigOperators

namespace Langlands.NormalizedIntertwining.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {ι : Type} [Fintype ι]
  {B₀ BJ BW BV : BlockShape N} {π₀ : Blocks F B₀} {πJ : Blocks F BJ}
  {πW : Blocks F BW} {πV : Blocks F BV}
  {θ₀ : (ι → ℂ) → Fin B₀.length → ℂ} {θJ : (ι → ℂ) → Fin BJ.length → ℂ}
  {θW : (ι → ℂ) → Fin BW.length → ℂ} {θV : (ι → ℂ) → Fin BV.length → ℂ}

private theorem compactPictureMap_commutes_compact {sJ : Fin BJ.length → ℂ}
    {sW : Fin BW.length → ℂ} (E : InducedMap πJ sJ πW sW)
    (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite πJ 0) :
    compactPictureMap E.1 (inducedRep πJ 0 k f) =
      inducedRep πW 0 k (compactPictureMap E.1 f) := by
  simp only [compactPictureMap, LinearMap.comp_apply, changeExponents_inducedRep_apply,
    (HarishChandraPair.mem_coefficientIntertwiners.mp E.2).1]

/-- If the range of an entire numerator is contained in the image of a fixed
compact-picture inclusion, and equals it at `s`, a cleared composite with
regular denominator at `s` supplies a regular presentation on that image.
The ambient denominator is a product of affine hyperplane forms through `s`
and an entire factor nonzero at `s`. -/
theorem exists_regularQuotient_of_hyperplaneProduct
    (P₃ : MeromorphicFamily π₀ πW θ₀ θW) (P₅ : MeromorphicFamily π₀ πV θ₀ θV)
    (P₆ : MeromorphicFamily πW πV θW θV)
    (E : ∀ t, InducedMap πJ (θJ t) πW (θW t))
    (e : CompactChart F BJ →ₗ[ℂ] CompactChart F BW)
    (he : ∀ t f, compactRestriction ((E t).1 f) = e (compactRestriction f))
    (hinj : ∀ t, Function.Injective (E t).1)
    (hrange : ∀ t, LinearMap.range (P₃.num t).1 ≤ LinearMap.range (E t).1)
    {s : ι → ℂ} (hsurj : LinearMap.range (E s).1 ≤ LinearMap.range (P₃.num s).1)
    (hcomp : ∀ t f, (P₃.den t * P₆.den t) • (P₅.num t).1 f =
      P₅.den t • (P₆.num t).1 ((P₃.num t).1 f))
    (h₅s : P₅.den s ≠ 0)
    (L : List ((ι → ℂ) →L[ℂ] ℂ)) (hL : ∀ ℓ ∈ L, ℓ ≠ 0)
    (d : (ι → ℂ) → ℂ) (hd : Differentiable ℂ d) (hds : d s ≠ 0)
    (hfactor : ∀ t, P₆.den t = hyperplaneProduct L s t * d t)
    (hθJ : Continuous θJ) (hθV : Continuous θV)
    (hadmJ : IsAdmissibleGKModule (inducedRep πJ 0))
    (hadmW : ∀ i, IsAdmissibleGKModule (πW i).gkRep)
    (hadmV : ∀ i, IsAdmissibleGKModule (πV i).gkRep) :
    ∃ Q : MeromorphicFamily πJ πV θJ θV, Q.den = d ∧
      ∀ t f, P₆.den t • (Q.num t).1 f = Q.den t • (P₆.num t).1 ((E t).1 f) := by
  classical
  let e₀ := compactPictureMap (E s).1
  have hE₀ (t : ι → ℂ) : compactPictureMap (E t).1 = e₀ := by
    apply LinearMap.ext
    intro f
    apply compactRestriction_injective (π := πW) 0
    simp only [e₀, compactPictureMap, LinearMap.comp_apply, compactRestriction_changeExponents, he]
  have he₀ : Function.Injective e₀ := by
    intro f g h
    have h' := congrArg (changeExponents BW πW 0 (θW s)) h
    simp only [e₀, compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
      changeExponents_self_apply] at h'
    have h'' := congrArg (changeExponents BJ πJ (θJ s) 0) (hinj s h')
    simpa only [changeExponents_trans_apply, changeExponents_self_apply] using h''
  obtain ⟨R, hR⟩ := e₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he₀)
  have hRe (f : inducedKFinite πJ 0) : R (e₀ f) = f := LinearMap.congr_fun hR f
  let A (t : ι → ℂ) := R.comp (compactPictureMap (P₃.num t).1)
  have hA (t : ι → ℂ) (f : inducedKFinite π₀ 0) :
      e₀ (A t f) = compactPictureMap (P₃.num t).1 f := by
    let f' := changeExponents B₀ π₀ 0 (θ₀ t) f
    obtain ⟨v, hv⟩ := hrange t (LinearMap.mem_range_self (P₃.num t).1 f')
    have hx : e₀ (changeExponents BJ πJ (θJ t) 0 v) = compactPictureMap (P₃.num t).1 f := by
      rw [← hE₀ t]
      simp only [compactPictureMap, LinearMap.comp_apply, changeExponents_trans_apply,
        changeExponents_self_apply, hv, f']
    rw [← hx]
    change e₀ (R (compactPictureMap (P₃.num t).1 f)) = _
    rw [← hx, hRe]
  have hAs : Function.Surjective (A s) := by
    intro f
    let f' := changeExponents BJ πJ 0 (θJ s) f
    obtain ⟨v, hv⟩ := hsurj (LinearMap.mem_range_self (E s).1 f')
    refine ⟨changeExponents B₀ π₀ (θ₀ s) 0 v, he₀ ?_⟩
    rw [hA]
    simp only [compactPictureMap, e₀, LinearMap.comp_apply, changeExponents_trans_apply,
      changeExponents_self_apply, hv, f']
  have hAK (t : ι → ℂ) (k : Matrix.unitaryGroup (Fin N) F) (f : inducedKFinite π₀ 0) :
      A t (inducedRep π₀ 0 k f) = inducedRep πJ 0 k (A t f) := by
    apply he₀
    exact (hA t _).trans ((compactPictureMap_commutes_compact (P₃.num t) k f).trans
      ((congrArg (inducedRep πW 0 k) (hA t f).symm).trans
        (compactPictureMap_commutes_compact (E s) k (A t f)).symm))
  let b := hyperplaneProduct L s
  have hb₀ : ∃ t, b t ≠ 0 := by
    by_contra! hzero
    exact hyperplaneProduct_ne_zero L s hL (funext hzero)
  have hb : Dense {t | b t ≠ 0} :=
    dense_ne_zero_of_differentiable (differentiable_hyperplaneProduct L s) hb₀
  let P := P₆.precompFixedChart E e he
  have hdiv (f : inducedKFinite πJ 0) (k : unitaryCompact F N) (m : BV.Levi F) :
      ∃ q : (ι → ℂ) → ℂ, Differentiable ℂ q ∧
        ∀ t, b t * q t = P.chartNumerator t (compactRestriction f) k m := by
    obtain ⟨n, u, c, δ, hc, hδ, hδs, hLift⟩ :=
      exists_entire_lift_smul_of_compact_surjective_at (inducedRep π₀ 0) (inducedRep πJ 0)
        (inducedRep_has_finite_orbit 0) (inducedRep_weakly_continuous 0)
        (inducedRep_has_finite_orbit 0) (inducedRep_weakly_continuous 0) hadmJ A
        (fun v ℓ => P₃.differentiable_compactNumerator hadmW v (ℓ.comp R)) hAK hAs f
    let v (t : ι → ℂ) := ∑ j : Fin n, c j t • u j
    have hv (t : ι → ℂ) : A t (v t) = δ t • f := by
      simpa only [v, map_sum, map_smul] using (hLift t).symm
    have hLift' (t : ι → ℂ) :
        (P₃.num t).1 (changeExponents B₀ π₀ 0 (θ₀ t) (v t)) =
          δ t • (E t).1 (changeExponents BJ πJ 0 (θJ t) f) := by
      have hx := (hA t (v t)).symm.trans (congrArg e₀ (hv t))
      rw [← hE₀ t] at hx
      have hx' := congrArg (changeExponents BW πW 0 (θW t)) hx
      simpa only [compactPictureMap, LinearMap.comp_apply, map_smul,
        changeExponents_trans_apply, changeExponents_self_apply] using hx'
    have h₅ : Differentiable ℂ fun t => P₅.chartNumerator t (compactRestriction (v t)) k m := by
      simp only [v, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Differentiable.fun_sum fun j _ =>
        (hc j).mul (P₅.chartNumerator_differentiable (compactRestriction (u j)) k m)
    refine exists_entire_division_hyperplaneProduct L s hL
      (d := fun t => δ t * P₅.den t)
      (g := fun t => d t * P₃.den t * P₅.chartNumerator t (compactRestriction (v t)) k m)
      (hδ.mul P₅.den_differentiable) (mul_ne_zero hδs h₅s)
      (P.chartNumerator_differentiable (compactRestriction f) k m)
      ((hd.mul P₃.den_differentiable).mul h₅) ?_
    intro t
    have hx := congrArg (fun g : inducedKFinite πV (θV t) => compactRestriction g k m)
      (hcomp t (changeExponents B₀ π₀ 0 (θ₀ t) (v t)))
    have hx' : (P₃.den t * (b t * d t)) * P₅.chartNumerator t (compactRestriction (v t)) k m =
        P₅.den t * (δ t * P.chartNumerator t (compactRestriction f) k m) := by
      simpa only [map_smul, hLift', P₅.chart, P₆.chart, he, P, MeromorphicFamily.precompFixedChart,
        compactRestriction_changeExponents, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul,
        hfactor, b] using hx
    calc
      δ t * P₅.den t * P.chartNumerator t (compactRestriction f) k m =
          P₅.den t * (δ t * P.chartNumerator t (compactRestriction f) k m) := by ring
      _ = (P₃.den t * (b t * d t)) * P₅.chartNumerator t (compactRestriction (v t)) k m := hx'.symm
      _ = hyperplaneProduct L s t * (d t * P₃.den t *
          P₅.chartNumerator t (compactRestriction (v t)) k m) := by unfold b; ring
  obtain ⟨Q, hQ, hnum⟩ := P.exists_dividedNumerator hadmV hθJ hθV b d hb hd ⟨s, hds⟩ hdiv
  refine ⟨Q, hQ, fun t f => ?_⟩
  have hx : b t • (Q.num t).1 f = (P₆.num t).1 ((E t).1 f) :=
    LinearMap.congr_fun (congrArg Subtype.val (hnum t)) f
  rw [hQ, hfactor, mul_comm, ← smul_smul]
  exact congrArg (d t • ·) hx

end Langlands.NormalizedIntertwining.Archimedean
