import Langlands.Stabilization.Ordinary.Spectral.LaurentTorus
import Mathlib.RingTheory.Adjoin.FG

/-! # Uniform support of bounded sums of Laurent evaluations -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.Torus

variable {E J : Type*} {I : Type} [Fintype I]

/-- Functions in a Noetherian algebra with individually finite supports
have a common finite support. -/
theorem finite_visible_of_noetherian (R : Subalgebra ℂ (J → ℂ)) [IsNoetherianRing R]
    (D : E → R) (hf : ∀ f, (Function.support (D f).val).Finite) :
    {j | ∃ f, (D f).val j ≠ 0}.Finite := by
  have hg := (isNoetherian_def.mp (inferInstance : IsNoetherian R R))
    (Submodule.span R (Set.range D))
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range D)).mp hg
  have hfin : (⋃ u ∈ (s : Set R), Function.support u.val).Finite := by
    refine s.finite_toSet.biUnion fun u hu => ?_
    obtain ⟨f, rfl⟩ := hs hu
    exact hf f
  refine hfin.subset ?_
  rintro j ⟨f, hj⟩
  by_contra hn
  have hv : D f ∈ Submodule.span R (s : Set R) := by
    rw [← he]
    exact Submodule.subset_span ⟨f, rfl⟩
  apply hj
  generalize D f = d at hv ⊢
  induction hv using Submodule.span_induction with
  | mem u hu => exact Classical.byContradiction fun h => hn (Set.mem_biUnion hu h)
  | zero => rfl
  | add u v _ _ hu hv => exact (congrArg₂ (· + ·) hu hv).trans (add_zero _)
  | smul a u _ hu => exact (congrArg (a.val j * ·) hu).trans (mul_zero _)

/-- A Laurent polynomial evaluated on a family of points belongs to any
algebra containing their coordinates and reciprocal coordinates. -/
theorem laurent_comp_mem (R : Subalgebra ℂ (J → ℂ)) (y : J → I → ℂˣ)
    (hc : ∀ i, (fun j => (y j i : ℂ)) ∈ R)
    (hi : ∀ i, (fun j => (y j i : ℂ)⁻¹) ∈ R)
    {p : (I → ℂˣ) → ℂ} (hp : p ∈ laurentAlgebra I) : (fun j => p (y j)) ∈ R := by
  change p ∈ (laurentAlgebra I).toSubmodule at hp
  rw [laurent_span] at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨m, rfl⟩ := hq
    have he : (fun j => monomial m (y j)) = ∏ i, (fun j => (y j i : ℂ) ^ m i) := by
      funext j
      simp only [monomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, Finset.prod_apply]
    rw [he]
    apply R.prod_mem
    intro i _
    cases m i with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Pi.pow_def] using R.pow_mem (hc i) n
    | negSucc n =>
      simpa only [Int.negSucc_eq, ← Int.natCast_succ, zpow_neg, zpow_natCast, inv_pow, Pi.pow_def] using
        R.pow_mem (hi i) (n + 1)
  | zero => exact R.zero_mem
  | add p q _ _ hp hq => exact R.add_mem hp hq
  | smul a p _ hp => exact R.smul_mem hp a

/-- An expansion with a specified number of terms. Zero coefficients and
repeated points are allowed. -/
def EvaluationSum (φ : E → (I → ℂˣ) → ℂ) (n : ℕ) (d : E → ℂ) : Prop :=
  ∃ (c : Fin n → ℂ) (y : Fin n → I → ℂˣ), ∀ f, d f = ∑ k, c k * φ f (y k)

variable {φ : E → (I → ℂˣ) → ℂ} {n : ℕ} {D : J → E → ℂ}

/-- Pointwise finiteness implies simultaneous finiteness for a family of
bounded length on any collection of Laurent transforms. -/
theorem EvaluationSum.finite_visible (hp : ∀ f, φ f ∈ laurentAlgebra I)
    (hd : ∀ j, EvaluationSum φ n (D j))
    (hf : ∀ f, (Function.support fun j => D j f).Finite) :
    {j | ∃ f, D j f ≠ 0}.Finite := by
  choose c y he using fun j => hd j
  let C (k : Fin n) := fun j => c j k
  let Y (a : Fin n × I) := fun j => (y j a.1 a.2 : ℂ)
  let Z (a : Fin n × I) := fun j => (Y a j)⁻¹
  let S := Set.range C ∪ Set.range Y ∪ Set.range Z
  let R := Algebra.adjoin ℂ S
  have hS : S.Finite := ((Set.finite_range C).union (Set.finite_range Y)).union (Set.finite_range Z)
  have : IsNoetherianRing R := isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨S, hS, rfl⟩)
  have hm (f : E) : (fun j => D j f) ∈ R := by
    have eq : (fun j => D j f) = ∑ k, C k * (fun j => φ f (y j k)) := by
      funext j
      rw [Finset.sum_apply]
      exact he j f
    rw [eq]
    refine R.sum_mem fun k _ => R.mul_mem (Algebra.subset_adjoin
      (show C k ∈ S from Or.inl (Or.inl ⟨k, rfl⟩))) ?_
    exact laurent_comp_mem R (fun j => y j k)
      (fun i => Algebra.subset_adjoin (show Y (k,i) ∈ S from Or.inl (Or.inr ⟨(k,i), rfl⟩)))
      (fun i => Algebra.subset_adjoin (show Z (k,i) ∈ S from Or.inr ⟨(k,i), rfl⟩)) (hp f)
  exact finite_visible_of_noetherian R (fun f => ⟨_, hm f⟩) hf

theorem EvaluationSum.finite_samples (hp : ∀ f, φ f ∈ laurentAlgebra I)
    (hd : ∀ j, EvaluationSum φ n (D j))
    (hf : ∀ f, (Function.support fun j => D j f).Finite) :
    ∃ s : Finset (I → ℂˣ), ∀ f, (∀ y ∈ s, φ f y = 0) → ∀ j, D j f = 0 := by
  let K := {j | ∃ f, D j f ≠ 0}
  let : Fintype K := (EvaluationSum.finite_visible hp hd hf).fintype
  choose c y he using fun j => hd j
  refine ⟨Finset.univ.image (fun a : K × Fin n => y a.1.val a.2), fun f hv j => ?_⟩
  by_contra hn
  apply hn
  rw [he]
  refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hv _ ?_)
  exact Finset.mem_image.mpr ⟨(⟨j, f, hn⟩, k), Finset.mem_univ _, rfl⟩

end Langlands.Stabilization.Ordinary.Spectral.Torus
