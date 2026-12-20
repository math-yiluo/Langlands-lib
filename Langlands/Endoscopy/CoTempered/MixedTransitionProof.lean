import Langlands.Endoscopy.CoTempered.MixedTransition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The normalized transition on a nonsplit extension -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter Topology LocalFactor
universe g u v w

namespace MixedTransition
variable {G : Type g} [Group G] {U : Type u} [AddCommGroup U] [Module ℂ U]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}
  {E : Extension δ I π} {θ : G ≃* G} {r β : ℂ} {a b : ℂ → ℂ}
  (T : Comparison E θ r β a b)

private theorem Comparison.coefficient (ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0)
    (x : U) (ℓ : Module.Dual ℂ V) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      ℓ (T.middle z (E.j x)) = b z / a z * ℓ (E.j (T.diagonal z x)) := by
  filter_upwards [ha, T.natural x] with z haz h
  rw [div_mul_eq_mul_div, eq_div_iff haz, mul_comm]
  simpa only [map_smul, smul_eq_mul] using congrArg ℓ h

include T in
/-- One coefficient with nonvanishing denominator gives a holomorphic representative. -/
private theorem Comparison.regularRatio (ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0) :
    ∃ c, ExtendsAtZero (fun z => b z / a z) c := by
  have hn : ∃ x : U, x ≠ 0 := by
    by_contra! h
    exact E.nonsplit ⟨0, fun x => (h _).trans (h x).symm⟩
  obtain ⟨x, hx⟩ := hn
  have hj : E.j (T.diagonal 0 x) ≠ 0 := by
    rw [T.onDiag]
    exact (map_ne_zero_iff E.j E.inj).mpr (T.S.map_ne_zero_iff.mpr hx)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hj
  have hden : AnalyticAt ℂ (fun z => ℓ (E.j (T.diagonal z x))) 0 :=
    T.regSub x (ℓ.comp E.j.toLinearMap)
  refine ⟨_, _, (T.reg (E.j x) ℓ).div hden hℓ, rfl, ?_⟩
  filter_upwards [T.coefficient ha x ℓ,
    (hden.continuousAt.eventually_ne hℓ).filter_mono nhdsWithin_le_nhds] with z hz hne
  exact (eq_div_iff hne).mpr hz.symm

/-- Specialize against every algebraic linear form to recover a vector equality. -/
private theorem Comparison.specializeRatio (ha : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z ≠ 0)
    {c : ℂ} (hc : ExtendsAtZero (fun z => b z / a z) c) (x : U) :
    T.middle 0 (E.j x) = c • E.j (T.S x) := by
  obtain ⟨f, hf, rfl, he⟩ := hc
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul]
  change _ = f 0 * ℓ (E.j (T.S.toLinearMap x))
  rw [← T.onDiag]
  have hden : AnalyticAt ℂ (fun z => ℓ (E.j (T.diagonal z x))) 0 :=
    T.regSub x (ℓ.comp E.j.toLinearMap)
  suffices h : ExtendsAtZero (fun z => ℓ (T.middle z (E.j x)))
      (f 0 * ℓ (E.j (T.diagonal 0 x))) from
    ExtendsAtZero.unique ⟨_, T.reg (E.j x) ℓ, rfl, .refl ..⟩ h
  refine ⟨_, hf.mul hden, rfl, ?_⟩
  filter_upwards [T.coefficient ha x ℓ, he] with z hz hez
  exact hz.trans (congrArg (· * ℓ (E.j (T.diagonal z x))) hez)

/-- A twisted map into the kernel extending `j S` would split `j` after untwisting. -/
private theorem Comparison.noLift (D : Module.End ℂ V)
    (hker : ∀ x, E.q (D x) = 0) (ht : ∀ g x, D (I g x) = I (θ g) (D x))
    (hj : ∀ x, D (E.j x) = E.j (T.S x)) : False := by
  have hr (x : V) : D x ∈ E.j.toLinearMap.range := by
    rw [E.exactness]
    exact hker x
  let e := LinearEquiv.ofInjective E.j.toLinearMap E.inj
  let p := T.S.symm.toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ D.codRestrict _ hr
  have hp (x : V) : E.j (T.S (p x)) = D x := by
    change E.j (T.S (T.S.symm (e.symm ⟨D x, hr x⟩))) = D x
    rw [T.S.apply_symm_apply]
    exact LinearEquiv.ofInjective_symm_apply E.j.toLinearMap (h := E.inj) ⟨D x, hr x⟩
  have he (g : G) (x : V) : p (I g x) = δ g (p x) := by
    apply T.S.injective
    apply E.inj
    rw [hp, ht, T.twistsSub, E.j.isIntertwining, hp]
  apply E.nonsplit
  refine ⟨p.intertwiningMap_of_isIntertwiningMap I δ he, fun x => ?_⟩
  exact T.S.injective (E.inj ((hp (E.j x)).trans (hj x)))

private theorem Comparison.ratioValue (hβ : β ≠ 0) {c : ℂ}
    (hc : ∀ x, T.middle 0 (E.j x) = c • E.j (T.S x)) : c = r / β := by
  rw [eq_div_iff hβ, mul_comm]
  by_contra h
  have hd := sub_ne_zero.mpr h
  apply T.noLift ((β * c - r)⁻¹ • (β • T.middle 0 - T.signed))
  · intro x
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
      T.onQuot, T.quot, sub_self, smul_zero]
  · intro g x
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
      T.normalized, T.twists]
  · intro x
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, hc, T.sub]
    rw [smul_smul, ← sub_smul, inv_smul_smul₀ hd]

end MixedTransition

/-- The scalar comparing normalized operators on the diagonal is the ratio of
those of the signed action on the submodule and quotient. -/
theorem mixedTransition : MixedTransitionStatement.{g,u,v,w} := by
  intro G _ U _ _ V _ _ W _ _ δ I π E θ r β a b T hβ ha
  obtain ⟨c, hc⟩ := T.regularRatio ha
  have hs := T.specializeRatio ha hc
  rw [← T.ratioValue hβ hs]
  exact ⟨hc, hs⟩

end Langlands.Endoscopy.CoTempered
