import Langlands.Analysis.OneParameterSubgroup
import Langlands.Geometry.Manifold.LinearLieGroup.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smoothness of finite translation orbits along one-parameter products

Continuous left translation acts on the finite-dimensional span of the given
orbit. Its restriction to each one-parameter subgroup is an operator
exponential. This gives smoothness in a product of the corresponding parameters.
-/

open scoped ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℂ V]

private def leftTranslate (g : K) : C(K, V) →ₗ[ℂ] C(K, V) where
  toFun f := ⟨fun k => f (g⁻¹ * k), f.continuous.comp (continuous_const.mul continuous_id)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem contDiff_oneParameterEndomorphism {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (m : ℝ → E →L[ℝ] E) (hc : Continuous m)
    (h0 : m 0 = 1) (hm : ∀ x y, m (x + y) = m x * m y) : ContDiff ℝ ∞ m := by
  obtain ⟨X, hX⟩ := exists_exp_smul_of_continuous_oneParameter m hc h0 hm
  rw [funext hX]
  exact (LinearLieGroup.contDiff_exp (E →L[ℝ] E)).comp (contDiff_id.smul contDiff_const)

/-- In a product of continuous one-parameter subgroups, a continuous function
whose left translates span a finite-dimensional space is smooth in the real
parameters. -/
theorem contDiff_comp_oneParameterProduct_of_finiteOrbit (s : C(K, V))
    (hs : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun g : K => fun k => s (g⁻¹ * k))))
    {d : ℕ} (γ : Fin d → Multiplicative ℝ →* K)
    (hγ : ∀ i, Continuous fun t : ℝ => γ i (Multiplicative.ofAdd t)) (k₀ : K) :
    ContDiff ℝ ∞ (fun t : Fin d → ℝ =>
      s (k₀ * (List.ofFn fun i => γ i (Multiplicative.ofAdd (t i))).prod)) := by
  let W := Submodule.span ℂ (Set.range fun g : K => leftTranslate g s)
  let I : C(K, V) →ₗ[ℂ] (K → V) := ContinuousMap.coeFnLinearMap ℂ
  have hmap : W.map I =
      Submodule.span ℂ (Set.range fun g : K => fun k => s (g⁻¹ * k)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let : FiniteDimensional ℂ (W.map I) := hmap.symm ▸ hs
  let : FiniteDimensional ℂ W :=
    FiniteDimensional.of_injective (I.submoduleMap W) (fun u v huv => by
      apply Subtype.ext
      exact ContinuousMap.coe_injective (congrArg Subtype.val huv))
  let : FiniteDimensional ℝ W := FiniteDimensional.trans ℝ ℂ W
  have hTranslate (g h : K) (f : C(K, V)) :
      leftTranslate g (leftTranslate h f) = leftTranslate (g * h) f := by
    ext k
    change f (h⁻¹ * (g⁻¹ * k)) = f ((g * h)⁻¹ * k)
    rw [mul_inv_rev, mul_assoc]
  have hStable (g : K) {f : C(K, V)} (hf : f ∈ W) : leftTranslate g f ∈ W := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨h, rfl⟩ := hf
      exact hTranslate g h s ▸ Submodule.subset_span (Set.mem_range_self (g * h))
    | zero => rw [map_zero]; exact W.zero_mem
    | add f₁ f₂ _ _ h₁ h₂ =>
      rw [map_add]
      exact W.add_mem h₁ h₂
    | smul a f _ h =>
      rw [map_smul]
      exact W.smul_mem a h
  let R : K →* (W →L[ℝ] W) :=
    { toFun g := ((leftTranslate g).restrict (fun _ hf => hStable g hf)).restrictScalars ℝ
        |>.toContinuousLinearMap
      map_one' := by
        ext f k
        change f.val ((1 : K)⁻¹ * k) = f.val k
        simp
      map_mul' g h := by
        ext f k
        exact DFunLike.congr_fun (hTranslate g h f.val).symm k }
  have hR : Continuous R := continuous_clm_apply.2 fun f => by
    apply continuous_induced_rng.2
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : K × K => f.val (x.1⁻¹ * x.2))
    exact f.val.continuous.comp (continuous_fst.inv.mul continuous_snd)
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hγinv (i : Fin d) : ContDiff ℝ ∞ (fun t : ℝ =>
      R ((γ i (Multiplicative.ofAdd t))⁻¹)) := by
    simp only [← map_inv, ← ofAdd_neg]
    exact (contDiff_oneParameterEndomorphism (fun t => R (γ i (Multiplicative.ofAdd t)))
      (hR.comp (hγ i)) (by simp) (fun x y => by rw [ofAdd_add, map_mul, map_mul])).comp contDiff_neg
  have hprod (l : List (Fin d)) : ContDiff ℝ ∞ (fun t : Fin d → ℝ =>
      R (((l.map fun i => γ i (Multiplicative.ofAdd (t i))).prod)⁻¹)) := by
    induction l with
    | nil =>
      simpa only [List.map_nil, List.prod_nil, inv_one, map_one] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin d → ℝ => (1 : W →L[ℝ] W)))
    | cons i l ih =>
      simpa only [List.map_cons, List.prod_cons, mul_inv_rev, map_mul,
        ContinuousLinearMap.mul_def, Function.comp_def] using
        ih.clm_comp ((hγinv i).comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i))
  let v : W := ⟨leftTranslate k₀⁻¹ s, Submodule.subset_span (Set.mem_range_self _)⟩
  let ev : W →L[ℝ] V := (ContinuousMap.evalCLM ℝ (M := V) 1).comp
    ((W.subtypeL).restrictScalars ℝ)
  have h := ev.contDiff.comp ((hprod (List.finRange d)).clm_apply
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin d → ℝ => v)))
  have heq : (fun t : Fin d → ℝ =>
      ev (R (((List.finRange d).map fun i => γ i (Multiplicative.ofAdd (t i))).prod)⁻¹ v)) =
      (fun t => s (k₀ * (List.ofFn fun i => γ i (Multiplicative.ofAdd (t i))).prod)) := by
    funext t
    change s (k₀⁻¹⁻¹ * ((((List.finRange d).map fun i =>
      γ i (Multiplicative.ofAdd (t i))).prod)⁻¹⁻¹ * 1)) = _
    simp only [inv_inv, mul_one, List.finRange, List.map_ofFn, Function.comp_def]
  exact heq ▸ h

end Langlands.Archimedean
