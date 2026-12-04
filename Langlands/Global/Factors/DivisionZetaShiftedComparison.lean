import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.Global.Factors.ZetaHalfPlaneComparison

/-! # Comparison after translating the division zeta equation to center one half -/

noncomputable section

open Filter
open scoped Topology

set_option autoImplicit false

namespace Langlands.Global.FunctionalEquationComparison

open Langlands.Automorphic.DivisionHeckeClass Langlands.RankinSelberg

private theorem divisionZeta_translateReflection (n : ℕ) {Z Zd : ℂ → ℂ}
    (h : MeromorphicEq Z (fun u => Zd ((n : ℂ) - u))) :
    MeromorphicEq (fun s => Z (s + simpleZetaShift n))
      (fun s => Zd ((1 - s) + simpleZetaShift n)) := by
  intro z
  let e := Homeomorph.addRight (simpleZetaShift n)
  have ht : Tendsto e (𝓝[≠] z) (𝓝[≠] (z + simpleZetaShift n)) :=
    (e.map_punctured_nhds_eq z).le
  have harg (s : ℂ) : (n : ℂ) - (s + simpleZetaShift n) = 1 - s + simpleZetaShift n := by
    unfold simpleZetaShift
    ring
  have hg := (h (z + simpleZetaShift n)).comp_tendsto ht
  change (fun s => Z (s + simpleZetaShift n)) =ᶠ[𝓝[≠] z]
    (fun s => Zd ((n : ℂ) - (s + simpleZetaShift n))) at hg
  simpa only [harg] using hg

private theorem exists_finiteZetaProduct_halfPlane {ι : Type*}
    (S : Finset ι) (q : ι → ℕ) (I : ι → ℂ → ℂ) (R : ι → RatFunc ℂ)
    (hR : ∀ i ∈ S, HasRationalContinuation (q i) (I i) (R i)) :
    ∃ B : ℝ, ∀ s : ℂ, B < s.re →
      (∏ i ∈ S, I i s) = finiteZetaProduct S q R s := by
  classical
  have hlocal (i : S) := hR i.val i.property
  choose a ha using hlocal
  obtain ⟨B, hB⟩ := (Set.finite_range a).bddAbove
  refine ⟨B, fun s hs => Finset.prod_congr rfl fun i hi => ?_⟩
  exact (ha ⟨i, hi⟩ s ((hB (Set.mem_range_self ⟨i, hi⟩)).trans_lt hs)).2

/-- Two unshifted global equations at degree `n` compare the shifted finite local quotients.
The supplied finite factors are integrals at `s + (n - 1)/2`, with the corresponding
rational continuations. The direct and Fourier-dual exterior factors are shared on some
right half-plane. -/
theorem divisionZetaShiftedComparison {ι : Type*}
    (n : ℕ) (S : Finset ι) (q : ι → ℕ) (R Rd R₁ Rd₁ : ι → RatFunc ℂ)
    (Z Zd Z₁ Zd₁ E Ed : ℂ → ℂ) (I Id I₁ Id₁ : ι → ℂ → ℂ)
    (σ : ℝ)
    (hq : ∀ i ∈ S, 1 < q i) (hR : ∀ i ∈ S, R i ≠ 0 ∧ R₁ i ≠ 0)
    (hZ : Meromorphic Z) (hZd : Meromorphic Zd)
    (hZ₁ : Meromorphic Z₁) (hZd₁ : Meromorphic Zd₁)
    (hnon : ∃ u, AnalyticAt ℂ Z u ∧ Z u ≠ 0)
    (hI : ∀ i ∈ S, HasRationalContinuation (q i) (I i) (R i))
    (hId : ∀ i ∈ S, HasRationalContinuation (q i) (Id i) (Rd i))
    (hI₁ : ∀ i ∈ S, HasRationalContinuation (q i) (I₁ i) (R₁ i))
    (hId₁ : ∀ i ∈ S, HasRationalContinuation (q i) (Id₁ i) (Rd₁ i))
    (hfac : ∀ s : ℂ, σ < s.re →
      Z (s + simpleZetaShift n) = E s * (∏ i ∈ S, I i s) ∧
      Z₁ (s + simpleZetaShift n) = E s * (∏ i ∈ S, I₁ i s))
    (hfacd : ∀ s : ℂ, σ < s.re →
      Zd (s + simpleZetaShift n) = Ed s * (∏ i ∈ S, Id i s) ∧
      Zd₁ (s + simpleZetaShift n) = Ed s * (∏ i ∈ S, Id₁ i s))
    (heq : MeromorphicEq Z (fun u => Zd ((n : ℂ) - u)))
    (heq₁ : MeromorphicEq Z₁ (fun u => Zd₁ ((n : ℂ) - u))) :
    ∀ᶠ t : ℝ in atTop,
      (∏ i ∈ S, (Rd i).eval (RingHom.id ℂ) (spectralPoint (q i) (1 - (t : ℂ))) /
        (R i).eval (RingHom.id ℂ) (spectralPoint (q i) t)) =
      ∏ i ∈ S, (Rd₁ i).eval (RingHom.id ℂ) (spectralPoint (q i) (1 - (t : ℂ))) /
        (R₁ i).eval (RingHom.id ℂ) (spectralPoint (q i) t) := by
  obtain ⟨a, ha⟩ := exists_finiteZetaProduct_halfPlane S q I R hI
  obtain ⟨b, hb⟩ := exists_finiteZetaProduct_halfPlane S q Id Rd hId
  obtain ⟨c, hc⟩ := exists_finiteZetaProduct_halfPlane S q I₁ R₁ hI₁
  obtain ⟨e, he⟩ := exists_finiteZetaProduct_halfPlane S q Id₁ Rd₁ hId₁
  let σ₀ := max σ (max a (max b (max c e)))
  let δ := simpleZetaShift n
  have h₀ : ∃ z, AnalyticAt ℂ (fun s => Z (s + δ)) z ∧ Z (z + δ) ≠ 0 := by
    obtain ⟨u, hA, hu⟩ := hnon
    have h : u - δ + δ = u := sub_add_cancel _ _
    have hAu : AnalyticAt ℂ Z (u - δ + δ) := by rwa [h]
    have hshift : AnalyticAt ℂ (fun s : ℂ => s + δ) (u - δ) :=
      analyticAt_id.add analyticAt_const
    refine ⟨u - δ, ?_, by rwa [h]⟩
    exact hAu.comp (f := fun s : ℂ => s + δ) (x := u - δ) hshift
  have hr {s : ℂ} (hs : σ₀ < s.re) :
      σ < s.re ∧ a < s.re ∧ b < s.re ∧ c < s.re ∧ e < s.re := by
    have h₁ := (le_max_right σ _).trans_lt hs
    have h₂ := (le_max_right a _).trans_lt h₁
    have h₃ := (le_max_right b _).trans_lt h₂
    exact ⟨(le_max_left σ _).trans_lt hs, (le_max_left a _).trans_lt h₁,
      (le_max_left b _).trans_lt h₂, (le_max_left c e).trans_lt h₃,
      (le_max_right c e).trans_lt h₃⟩
  have h := zetaHalfPlaneComparison ι S q R Rd R₁ Rd₁
    (fun s => Z (s + δ)) (fun s => Zd (s + δ)) (fun s => Z₁ (s + δ)) (fun s => Zd₁ (s + δ))
    E Ed σ₀ 1 1 hq hR
    (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hZ)
    (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hZd)
    (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hZ₁)
    (Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hZd₁) h₀ one_ne_zero one_ne_zero
    (fun s hs => by
      obtain ⟨hσ, ha₀, _, hc₀, _⟩ := hr hs
      rw [← ha s ha₀, ← hc s hc₀]
      exact hfac s hσ)
    (fun s hs => by
      obtain ⟨hσ, _, hb₀, _, he₀⟩ := hr hs
      rw [← hb s hb₀, ← he s he₀]
      exact hfacd s hσ)
    (by simpa only [δ, one_mul] using divisionZeta_translateReflection n heq)
    (by simpa only [δ, one_mul] using divisionZeta_translateReflection n heq₁)
  simpa only [div_one, one_mul] using h

end Langlands.Global.FunctionalEquationComparison
