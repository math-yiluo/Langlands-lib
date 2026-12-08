import Langlands.Representation.Archimedean.WeakTaylorPoleCancellation

/-!
# Proof of weak Taylor pole cancellation

Finite-dimensional ranges realize the scalar derivatives as vectors. The Cauchy
product with the reverse map then gives vanishing of the low-degree coefficients.
-/

noncomputable section

open Filter Langlands.Archimedean.RealBlockMultiplierAnalytic
open scoped Topology

namespace Langlands.Archimedean.WeakTaylorAffineIntertwiner

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Local finite-dimensionality on each input realizes the weak Taylor coefficients
as linear maps of the original spaces. -/
theorem exists_hasWeakTaylorCoefficients (T : ℂ → V →ₗ[ℂ] W)
    (hT : ∀ v, IsWeaklyAnalyticAt (fun z => T z v) 0)
    (hfinite : ∀ v, ∃ L : Submodule ℂ W, FiniteDimensional ℂ L ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), T z v ∈ L) :
    ∃ A : ℕ → V →ₗ[ℂ] W, HasWeakTaylorCoefficients T A := by
  have hex (d : ℕ) (v : V) :
      ∃ w : W, ∀ ℓ : Module.Dual ℂ W,
        ℓ w = iteratedDeriv d (fun z => ℓ (T z v)) 0 / (d.factorial : ℂ) := by
    obtain ⟨L, hdim, hL⟩ := hfinite v
    let := hdim
    obtain ⟨Q, hQ⟩ := L.exists_isCompl
    let e := Module.finBasis ℂ L
    let c (i : Fin (Module.finrank ℂ L)) : Module.Dual ℂ W :=
      (e.coord i).comp (L.projectionOnto Q hQ)
    refine ⟨∑ i, (iteratedDeriv d (fun z => c i (T z v)) 0 / (d.factorial : ℂ)) •
      (e i : W), fun ℓ => ?_⟩
    have heq : (fun z => ℓ (T z v)) =ᶠ[𝓝 (0 : ℂ)]
        fun z => ∑ i, c i (T z v) * ℓ (e i) := by
      filter_upwards [hL] with z hz
      have h := congrArg (ℓ.comp L.subtype) (e.sum_repr ⟨T z v, hz⟩)
      simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply,
        Submodule.subtype_apply] at h
      have hp : L.projectionOnto Q hQ (T z v) = ⟨T z v, hz⟩ :=
        Submodule.projectionOnto_apply_left hQ ⟨T z v, hz⟩
      simpa only [c, LinearMap.comp_apply, hp, Module.Basis.coord_apply] using h.symm
    have han (i : Fin (Module.finrank ℂ L)) :
        AnalyticAt ℂ (fun z => c i (T z v) * ℓ (e i)) 0 := (hT v (c i)).mul analyticAt_const
    rw [heq.iteratedDeriv_eq d, iteratedDeriv_fun_sum (fun i _ => (han i).contDiffAt),
      Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_mul_const_field, map_smul, smul_eq_mul, mul_div_right_comm]
  choose coef hcoef using hex
  let A (d : ℕ) : V →ₗ[ℂ] W :=
    { toFun := coef d
      map_add' := fun v w => by
        apply Module.eval_apply_injective ℂ
        ext ℓ
        change ℓ (coef d (v + w)) = ℓ (coef d v + coef d w)
        rw [map_add, hcoef, hcoef d v, hcoef d w, ← add_div]
        congr 1
        have he : (fun z => ℓ (T z (v + w))) =
            fun z => ℓ (T z v) + ℓ (T z w) := by simp
        rw [he, iteratedDeriv_fun_add (hT v ℓ).contDiffAt (hT w ℓ).contDiffAt]
      map_smul' := fun a v => by
        apply Module.eval_apply_injective ℂ
        ext ℓ
        change ℓ (coef d (a • v)) = ℓ (a • coef d v)
        rw [map_smul, smul_eq_mul, hcoef, hcoef d v]
        have he : (fun z => ℓ (T z (a • v))) = fun z => a * ℓ (T z v) := by simp
        rw [he, iteratedDeriv_const_mul_field, mul_div_assoc] }
  exact ⟨A, hcoef⟩

/-- An injective reverse value removes the pole from the forward family. -/
theorem weakTaylorPoleCancellation : WeakTaylorPoleCancellationStatement (V := V) (W := W) := by
  intro T U b q hT hU hfiniteT hfiniteU hb horder hinj heq
  obtain ⟨A, hA⟩ := exists_hasWeakTaylorCoefficients T hT hfiniteT
  obtain ⟨C, hC⟩ := exists_hasWeakTaylorCoefficients U hU hfiniteU
  have hC0 : C 0 = U 0 := by
    ext w : 1
    apply Module.eval_apply_injective ℂ
    ext ℓ
    simpa using hC 0 w ℓ
  have hcomp := ((weakTaylorComposition T U A C hT hA hU hC hfiniteT).2).congr heq
  have hzero (d : ℕ) (hd : d < q) : cauchyCoefficient A C d = 0 := by
    ext v : 1
    apply Module.eval_apply_injective ℂ
    ext ℓ
    change ℓ (cauchyCoefficient A C d v) = ℓ (0 : V)
    have hderiv := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hb).mp horder d hd
    simp only [hcomp d v ℓ, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, smul_eq_mul, iteratedDeriv_mul_const_field, hderiv, zero_mul,
      zero_div, map_zero]
  have hlow (d : ℕ) (hd : d < q) : A d = 0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      have hc := hzero d hd
      unfold cauchyCoefficient at hc
      rw [Finset.sum_eq_single d] at hc
      · rw [Nat.sub_self, hC0] at hc
        ext v : 1
        apply hinj
        rw [LinearMap.zero_apply, map_zero, ← LinearMap.comp_apply, hc, LinearMap.zero_apply]
      · intro a ha hne
        have had : a < d := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) hne
        rw [ih a had (had.trans hd), LinearMap.comp_zero]
      · simp
  exact ⟨A, hA, hlow, weakTaylorNormalization T A q hT hA hlow⟩

end Langlands.Archimedean.WeakTaylorAffineIntertwiner
