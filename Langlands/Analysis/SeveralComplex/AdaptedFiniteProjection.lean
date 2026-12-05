import Langlands.Analysis.SeveralComplex.FiniteProjectionTangent
import Langlands.CommutativeAlgebra.AdaptedNoetherNormalization
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Finite projections adapted to a complex tangent space

Noether normalization can be modified by adding powers of centered normalizing coordinates to
linear forms. For sufficiently large powers the projection is finite, and its differential is
that of the chosen linear forms. This gives a finite projection whose differential on a
parametrized tangent space is an isomorphism.
-/

open Function (Surjective Injective Bijective bijective_id)
open Filter MvPolynomial
open scoped BigOperators Topology

noncomputable section

namespace Langlands.Analysis.SeveralComplex

open Langlands.CommutativeAlgebra

variable {B : Type*} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]

/-- Polynomial coordinates for a finite projection may be chosen to restrict to local
coordinates on an analytic parametrization with injective derivative. The dependence
hypothesis bounds the number of normalizing coordinates by the parameter dimension. -/
theorem exists_integral_projection_with_bijective_fderiv {m d : ℕ}
    (b : Fin m → B) (hb : Surjective (aeval b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B))
    (hdep : ∀ a : Fin (d + 1) → B, ∃ F : MvPolynomial (Fin (d + 1)) ℂ,
      F ≠ 0 ∧ aeval a F = 0)
    {u : (Fin d → ℂ) → Fin m → ℂ} {z : Fin d → ℂ} (hu : AnalyticAt ℂ u z)
    (huinj : Injective (fderiv ℂ u z)) :
    ∃ P : Fin d → MvPolynomial (Fin m) ℂ,
      (aeval fun i => aeval b (P i) : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B).IsIntegral ∧
      Bijective (fderiv ℂ (fun x => polyMap P (u x)) z) := by
  classical
  obtain ⟨r, g, hg, hgint⟩ := exists_integral_inj_algHom_of_fg ℂ B
  let w (i : Fin r) := g (X i)
  have hw : (aeval w : MvPolynomial (Fin r) ℂ →ₐ[ℂ] B) = g := (aeval_unique g).symm
  have hrd : r ≤ d := by
    by_contra hn
    have hle : d + 1 ≤ r := by omega
    obtain ⟨F, hF, hFa⟩ := hdep (w ∘ Fin.castLE hle)
    apply hF
    apply rename_injective _ (Fin.castLE_injective hle)
    apply hg
    rw [← hw, map_zero, aeval_rename]
    exact hFa
  let w' (i : Fin d) : B := if hi : (i : ℕ) < r then w ⟨i, hi⟩ else 0
  have hw' : ∀ i : Fin r, w' (Fin.castLE hrd i) = w i := fun i =>
    dite_eq_left i.isLt
  have hwint : (aeval w' : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B).IsIntegral := by
    intro x
    obtain ⟨p, hp, hx⟩ := hgint x
    refine ⟨p.map (rename (R := ℂ) (Fin.castLE hrd)).toRingHom, hp.map _, ?_⟩
    change Polynomial.eval₂ (aeval w').toRingHom x _ = 0
    rw [Polynomial.eval₂_map]
    have he : (aeval w').comp (rename (Fin.castLE hrd)) = g := by
      rw [← hw]
      apply algHom_ext
      intro i
      simpa only [AlgHom.comp_apply, rename_X, aeval_X] using hw' i
    change Polynomial.eval₂ ((aeval w').comp (rename (Fin.castLE hrd))).toRingHom x p = 0
    rw [he]
    exact hx
  choose Z hZ using fun i => hb (w' i)
  obtain ⟨L, hL⟩ := (fderiv ℂ u z).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr huinj)
  let ell (i : Fin d) : MvPolynomial (Fin m) ℂ :=
    ∑ j, C (L (Pi.single j 1) i) * X j
  have hell (x : Fin m → ℂ) (i : Fin d) : eval x (ell i) = L x i := by
    simp only [ell, map_sum, map_mul, eval_C, eval_X]
    have hx : (∑ j : Fin m, x j • Pi.single j (1 : ℂ)) = x := by
      rw [← Finset.univ_sum_single x]
      apply Finset.sum_congr rfl
      intro j _
      ext i
      by_cases hi : i = j <;> simp [Pi.single_apply, hi]
    have he := congrArg (fun y => L y i) hx
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using he
  let c (i : Fin d) := eval (u z) (Z i)
  obtain ⟨K₀, hK₀⟩ := isIntegral_aeval_add_sub_pow w' (fun i => aeval b (ell i)) c hwint
  let K := K₀ + 2
  let P (i : Fin d) := ell i + (Z i - C (c i)) ^ K
  refine ⟨P, ?_, ?_⟩
  · simpa only [P, map_add, map_sub, map_pow, aeval_C, hZ] using hK₀ K (by dsimp [K]; omega)
  have hlin : HasFDerivAt (fun x => L (u x)) (ContinuousLinearMap.id ℂ _) z := by
    have hh := L.toContinuousLinearMap.hasFDerivAt.comp z hu.differentiableAt.hasFDerivAt
    refine hh.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hL v
  have hd : HasFDerivAt (fun x => polyMap P (u x)) (ContinuousLinearMap.id ℂ _) z := by
    apply hasFDerivAt_pi''
    intro i
    let pr : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hl : HasFDerivAt (fun x => L (u x) i)
        (pr.comp (ContinuousLinearMap.id ℂ _)) z := pr.hasFDerivAt.comp z hlin
    have hZan : AnalyticAt ℂ (fun y : Fin m → ℂ => eval y (Z i)) (u z) :=
      AnalyticOnNhd.eval_mvPolynomial (Z i) (u z) trivial
    have hZf : DifferentiableAt ℂ (fun x => eval (u x) (Z i)) z :=
      (hZan.comp hu).differentiableAt
    have hh := (hZf.hasFDerivAt.sub (hasFDerivAt_const (c i) z)).pow K
    have hh0 : HasFDerivAt (fun x => (eval (u x) (Z i) - c i) ^ K)
        (0 : (Fin d → ℂ) →L[ℂ] ℂ) z := by
      have hk : K - 1 ≠ 0 := by dsimp [K]; omega
      refine hh.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp [Pi.sub_apply, c, zero_pow hk]
    have hf : (fun x => polyMap P (u x) i) =
        (fun x => L (u x) i) + (fun x => (eval (u x) (Z i) - c i) ^ K) := by
      funext x
      simp [polyMap, P, hell]
    rw [hf]
    simpa only [add_zero] using hl.add hh0
  rw [hd.fderiv]
  exact bijective_id

/-- The adapted finite projection has monic equations and a discriminant, and the discriminant
pulls back to a polynomial that is nonzero in the coordinate algebra. -/
theorem exists_finiteProjectionData_of_tangent {m d : ℕ}
    (b : Fin m → B) (hb : Surjective (aeval b : MvPolynomial (Fin m) ℂ →ₐ[ℂ] B))
    (hdep : ∀ a : Fin (d + 1) → B, ∃ F : MvPolynomial (Fin (d + 1)) ℂ,
      F ≠ 0 ∧ aeval a F = 0)
    {Y : Set (Fin m → ℂ)} (hY : IsClosed Y)
    (hzero : ∀ F : MvPolynomial (Fin m) ℂ, aeval b F = 0 → ∀ y ∈ Y, eval y F = 0)
    {u : (Fin d → ℂ) → Fin m → ℂ} {z : Fin d → ℂ} (hu : AnalyticAt ℂ u z)
    (huY : ∀ᶠ x in 𝓝 z, u x ∈ Y) (huinj : Injective (fderiv ℂ u z)) :
    ∃ D : FiniteProjectionData (Fin m) (Fin d), D.Y = Y ∧
      Bijective (fderiv ℂ (fun x => polyMap D.P (u x)) z) ∧
      aeval b (bind₁ D.P D.δ) ≠ 0 := by
  classical
  obtain ⟨P, hPint, hPbij⟩ := exists_integral_projection_with_bijective_fderiv b hb hdep hu huinj
  let g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B := aeval fun i => aeval b (P i)
  obtain ⟨μ, δ, hμ, hroot, hδ, hsimple⟩ := exists_separable_equations g hPint b
  have heval (y : Fin m → ℂ) (hy : y ∈ Y) :
      ∃ e : B →ₐ[ℂ] ℂ, (∀ j, e (b j) = y j) ∧
        e.toRingHom.comp g.toRingHom = eval (polyMap P y) := by
    let e := AlgHom.liftOfSurjective (aeval b) hb (aeval y) (fun F hF => hzero F hF y hy)
    have he (F : MvPolynomial (Fin m) ℂ) : e (aeval b F) = eval y F :=
      AlgHom.liftOfSurjective_apply _ _ _ _ F
    have he' (j : Fin m) : e (b j) = y j := by simpa only [aeval_X, eval_X] using he (X j)
    refine ⟨e, he', RingHom.ext fun F => ?_⟩
    change e (g F) = _
    rw [show g F = aeval b (bind₁ P F) from (aeval_bind₁ b P F).symm, he]
    exact aeval_bind₁ y P F
  let D : FiniteProjectionData (Fin m) (Fin d) :=
    { Y := Y
      P := P
      μ := μ
      δ := δ
      isClosed := hY
      monic := hμ
      root := fun y hy j => by
        obtain ⟨e, he, heg⟩ := heval y hy
        have h := congrArg e.toRingHom (hroot j)
        rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, heg,
          show e.toRingHom (b j) = y j from he j] at h
        rwa [Polynomial.eval_map]
      δ_ne_zero := hδ
      simple := hsimple }
  refine ⟨D, rfl, hPbij, fun h => ?_⟩
  let π := fun x => polyMap P (u x)
  have hπ : AnalyticAt ℂ π z := (analyticAt_polyMap P _).comp hu
  let e : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ π z).toLinearMap hPbij).toContinuousLinearEquiv
  have hπ' : HasStrictFDerivAt π (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) z :=
    hπ.hasStrictFDerivAt
  have hvan : ∀ᶠ x in 𝓝 z, eval (π x) δ = 0 := by
    filter_upwards [huY] with x hx
    have h' := hzero _ h (u x) hx
    rwa [show eval (u x) (bind₁ P δ) = eval (π x) δ from aeval_bind₁ (u x) P δ] at h'
  have hnhds : {v | eval v δ = 0} ∈ 𝓝 (π z) := by
    rw [← hπ'.map_nhds_eq_of_equiv]
    exact hvan
  obtain ⟨v, hne, hv⟩ := (dense_setOf_eval_ne_zero hδ).inter_nhds_nonempty hnhds
  exact hne hv

end Langlands.Analysis.SeveralComplex
