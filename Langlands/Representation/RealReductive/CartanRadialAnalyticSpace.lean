import Langlands.Representation.RealReductive.CartanRadialEigenfunction
import Langlands.Representation.RealReductive.LieAlgebra
import Mathlib.RingTheory.Invariant.Basic

/-! # Finite-dimensional spaces of solutions of the invariant radial equations -/

noncomputable section

set_option autoImplicit false

open NormedSpace Set

namespace Langlands.RealReductive

variable {A W : Type*} [CommRing A] [Algebra ℂ A] [Group W] [Finite W]

private theorem exists_finite_radial_quotient [Algebra.FiniteType ℂ A]
    (action : W →* A ≃ₐ[ℂ] A) (χ : A → ℂ) :
    ∃ J : Ideal A, FiniteDimensional ℂ (A ⧸ J) ∧
      ∀ I : Ideal A, (∀ p : A, (∀ j, action j p = p) → p - algebraMap ℂ A (χ p) ∈ I) → J ≤ I := by
  let : MulSemiringAction W A :=
    { smul := fun w a => action w a
      one_smul := fun a => DFunLike.congr_fun (map_one action) a
      mul_smul := fun w v a => DFunLike.congr_fun (map_mul action w v) a
      smul_zero := fun w => map_zero (action w)
      smul_add := fun w => map_add (action w)
      smul_one := fun w => map_one (action w)
      smul_mul := fun w => map_mul (action w) }
  let : SMulCommClass W ℂ A := ⟨fun w c a => map_smul (action w) c a⟩
  let B := FixedPoints.subalgebra ℂ A W
  let : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  let : Module.Finite B A := (Algebra.IsInvariant.isIntegral B A W).finite
  let J := Ideal.span (Set.range fun p : B => p.val - algebraMap ℂ A (χ p.val))
  refine ⟨J, ?_, fun I hI => Ideal.span_le.mpr ?_⟩
  · let q := Ideal.Quotient.mkₐ ℂ J
    have hq (b : B) : q b.val = algebraMap ℂ (A ⧸ J) (χ b.val) := by
      rw [← q.commutes]
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self b))
    obtain ⟨s, hs⟩ := (Module.finite_def (R := B) (M := A)).mp inferInstance
    classical
    refine ⟨s.image q, eq_top_iff.mpr fun y hy => ?_⟩
    clear hy
    obtain ⟨x, rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) y
    have hx : x ∈ Submodule.span B (s : Set A) := hs.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span (Finset.mem_image_of_mem q ha)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul b p _ hp =>
      change q (b.val * p) ∈ _
      rw [map_mul, hq, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hp
  · rintro _ ⟨b, rfl⟩
    exact hI b.val b.property

section Transport

variable {Q : Type*} [NormedRing Q] [NormedAlgebra ℝ Q] [FiniteDimensional ℝ Q]

private theorem hasDerivAt_pairing (L : ℝ → Q →ₗ[ℝ] ℂ) (t : ℝ) (L' : Q →ₗ[ℝ] ℂ)
    (hL : ∀ q, HasDerivAt (fun s => L s q) (L' q) t)
    (f : ℝ → Q) (f' : Q) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => L s (f s)) (L t f' + L' (f t)) t := by
  let b := Module.finBasis ℝ Q
  have he (l : Q →ₗ[ℝ] ℂ) (q : Q) : ∑ i, b.repr q i • l (b i) = l q := by
    simp only [← map_smul, ← map_sum, b.sum_repr]
  have hd (i) : HasDerivAt (fun s => b.repr (f s) i • L s (b i))
      (b.repr (f t) i • L' (b i) + b.repr f' i • L t (b i)) t := by
    have hc : HasDerivAt (fun s => b.repr (f s) i) (b.repr f' i) t :=
      (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
    exact hc.smul (hL (b i))
  simpa only [Finset.sum_add_distrib, he, add_comm] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)

/-- Pair the moving jet with the exponential of the remaining displacement. -/
private theorem radial_transport (L : ℝ → Q →ₗ[ℝ] ℂ) (a : Q)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HasDerivAt (fun s => L s q) (L t (a * q)) t) :
    L 1 1 = L 0 (exp a) := by
  let : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  let f (s : ℝ) := exp ((1 - s) • a)
  let g (s : ℝ) := L s (f s)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g 0 t := by
    have hf : HasDerivAt f (-(a * f t)) t := by
      have hd := (hasDerivAt_exp_smul_const' a (1 - t)).scomp t
        ((hasDerivAt_id' t).const_sub 1)
      rw [neg_smul, one_smul] at hd
      exact hd
    have h := hasDerivAt_pairing L t ((L t).comp (Algebra.lmul ℝ Q a)) (hL t ht) f _ hf
    change HasDerivAt g (L t (-(a * f t)) + L t (a * f t)) t at h
    rwa [map_neg, neg_add_cancel] at h
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := 0)
    (fun t ht => (hg t ht).differentiableAt) (fun t ht => by rw [(hg t ht).deriv, norm_zero])
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa [g, f, sub_eq_zero] using he

end Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

universe w

/-- The invariant equations give one finite-dimensional space of entire real analytic
functions for all regular segments based at zero. The character need only be specified on
invariant symbols, and no regularity of an infinitesimal parameter is required. -/
theorem exists_analyticSpace_of_invariant_radial_eigen [Algebra.FiniteType ℂ A]
    (action : W →* A ≃ₐ[ℂ] A) (χ : A → ℂ)
    (symbol : E →ₗ[ℝ] A) :
    ∃ S : Submodule ℂ (E → ℂ), FiniteDimensional ℂ S ∧
      (∀ f ∈ S, AnalyticOnNhd ℝ f univ) ∧
      ∀ {M : Type w} [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
        (m : M), (∀ b : A, (∀ j, action j b = b) → b • m = χ b • m) →
        ∀ (U : Set E) (ev : M →ₗ[ℂ] (E → ℂ)), IsCartanDirectionalAction U ev symbol →
        ∃ f ∈ S, ∀ x : E, (∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) → f x = ev m x := by
  obtain ⟨J, hJ, hmin⟩ := exists_finite_radial_quotient action χ
  let Q := A ⧸ J
  let : Algebra ℝ Q := Algebra.complexToReal
  let : FiniteDimensional ℂ Q := hJ
  let : FiniteDimensional ℝ Q := Module.Finite.trans ℂ Q
  let := regularNormedRing Q
  let := regularNormedAlgebra Q
  let : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  let d : E →L[ℝ] Q := (((Ideal.Quotient.mkₐ ℂ J).toLinearMap.restrictScalars ℝ).comp symbol).toContinuousLinearMap
  let T : Module.Dual ℂ Q →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun l x => l (exp (d x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨T.range, Module.Finite.range T, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩ x _
    exact ((l.restrictScalars ℝ).toContinuousLinearMap.analyticAt _).comp
      ((exp_analytic _).comp (d.analyticAt x))
  intro M _ _ _ _ m hm U ev hev
  let F := LinearMap.toSpanSingleton A M m
  have hker : J ≤ LinearMap.ker F := by
    apply hmin
    intro p hp
    change (p - algebraMap ℂ A (χ p)) • m = 0
    rw [sub_smul, algebraMap_smul, hm p hp, sub_self]
  let lift : Q →ₗ[A] M := J.liftQ F hker
  let L : E → Module.Dual ℂ Q := fun x =>
    (LinearMap.proj x).comp (ev.comp (lift.restrictScalars ℂ))
  refine ⟨T (L 0), ⟨_, rfl⟩, fun x hx => ?_⟩
  have he := radial_transport (fun t => (L (t • x)).restrictScalars ℝ) (d x) (by
    intro t ht q
    obtain ⟨hd, hd'⟩ := hev (lift q) _ (hx t ht)
    have ht' : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    have he := hd.hasFDerivAt.comp_hasDerivAt t ht'
    rw [hd' x, ← map_smul lift] at he
    exact he)
  simp only [one_smul, zero_smul, LinearMap.restrictScalars_apply] at he
  have hl : lift 1 = m := (show lift 1 = (1 : A) • m from rfl).trans (one_smul A m)
  change L 0 (exp (d x)) = _
  rw [← he]
  change ev (lift 1) x = ev m x
  rw [hl]

end Langlands.RealReductive
