import Langlands.Representation.Archimedean.CompactCyclicCornerIdentity
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Operators satisfying the linear relations among matrix coefficients

For a representation `ρ : G →* (E →L[ℂ] E)` on a complex Hilbert space,
`coefficientClosure ρ` is the set of operators `T` such that `∑ⱼ ⟪yⱼ, T xⱼ⟫ = 0` whenever
`∑ⱼ ⟪yⱼ, ρ(g) xⱼ⟫ = 0` for all `g`.
-/

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Archimedean

section Closure

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The operators `T` satisfying every finite linear relation `∑ⱼ ⟪yⱼ, ρ(g) xⱼ⟫ = 0` (for all
`g`) among matrix coefficients of `ρ`: `∑ⱼ ⟪yⱼ, T xⱼ⟫ = 0` whenever the relation holds. -/
def coefficientClosure (ρ : G →* (E →L[ℂ] E)) : Set (E →L[ℂ] E) :=
  {T | ∀ (J : Type) [Fintype J] (x y : J → E), (∀ g, ∑ j, ⟪y j, ρ g (x j)⟫_ℂ = 0) →
    ∑ j, ⟪y j, T (x j)⟫_ℂ = 0}

variable (ρ : G →* (E →L[ℂ] E))

omit [CompleteSpace E] in
theorem map_mem_coefficientClosure (g : G) : ρ g ∈ coefficientClosure ρ :=
  fun _ _ _ _ h => h g

omit [CompleteSpace E] in
theorem one_mem_coefficientClosure : (1 : E →L[ℂ] E) ∈ coefficientClosure ρ := by
  simpa only [map_one] using map_mem_coefficientClosure ρ 1

omit [CompleteSpace E] in
theorem zero_mem_coefficientClosure : (0 : E →L[ℂ] E) ∈ coefficientClosure ρ := by
  intro J _ x y _
  simp

omit [CompleteSpace E] in
theorem add_mem_coefficientClosure {S T : E →L[ℂ] E} (hS : S ∈ coefficientClosure ρ)
    (hT : T ∈ coefficientClosure ρ) : S + T ∈ coefficientClosure ρ := by
  intro J _ x y h
  simp only [add_apply, inner_add_right, Finset.sum_add_distrib,
    hS J x y h, hT J x y h, add_zero]

omit [CompleteSpace E] in
theorem smul_mem_coefficientClosure (c : ℂ) {T : E →L[ℂ] E} (hT : T ∈ coefficientClosure ρ) :
    c • T ∈ coefficientClosure ρ := by
  intro J _ x y h
  simp only [smul_apply, inner_smul_right, ← Finset.mul_sum,
    hT J x y h, mul_zero]

theorem mul_mem_coefficientClosure {S T : E →L[ℂ] E} (hS : S ∈ coefficientClosure ρ)
    (hT : T ∈ coefficientClosure ρ) : S * T ∈ coefficientClosure ρ := by
  intro J _ x y h
  have h1 (g : G) : ∑ j, ⟪y j, S (ρ g (x j))⟫_ℂ = 0 :=
    hS J (fun j => ρ g (x j)) y fun g' => by
      simpa only [map_mul, mul_apply_eq_comp] using h (g' * g)
  have h2 : ∑ j, ⟪S.adjoint (y j), T (x j)⟫_ℂ = 0 :=
    hT J x (fun j => S.adjoint (y j)) fun g => by
      simpa only [ContinuousLinearMap.adjoint_inner_left] using h1 g
  simpa only [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp] using h2

theorem adjoint_mem_coefficientClosure (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) {T : E →L[ℂ] E}
    (hT : T ∈ coefficientClosure ρ) : T.adjoint ∈ coefficientClosure ρ := by
  intro J _ x y h
  have hinv (g : G) (u v : E) : ⟪ρ g u, v⟫_ℂ = ⟪u, ρ g⁻¹ v⟫_ℂ := by
    rw [← hu g u (ρ g⁻¹ v), ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  have h' : ∑ j, ⟪x j, T (y j)⟫_ℂ = 0 := by
    refine hT J y x fun g => ?_
    calc
      ∑ j, ⟪x j, ρ g (y j)⟫_ℂ = ∑ j, star ⟪y j, ρ g⁻¹ (x j)⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hinv, ← inner_conj_symm]
        rfl
      _ = star (∑ j, ⟪y j, ρ g⁻¹ (x j)⟫_ℂ) := (star_sum _ _).symm
      _ = 0 := by rw [h g⁻¹, star_zero]
  calc
    ∑ j, ⟪y j, T.adjoint (x j)⟫_ℂ = ∑ j, star ⟪x j, T (y j)⟫_ℂ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
      rfl
    _ = star (∑ j, ⟪x j, T (y j)⟫_ℂ) := (star_sum _ _).symm
    _ = 0 := by rw [h', star_zero]

/-- The vector form: a finite vector relation `∑ⱼ cⱼ Lⱼ ρ(g) vⱼ = 0` (for all `g`) also holds
with `ρ(g)` replaced by an operator of `coefficientClosure ρ`. -/
theorem sum_smul_apply_eq_zero_of_mem_coefficientClosure {J : Type} [Fintype J] {T : E →L[ℂ] E}
    (hT : T ∈ coefficientClosure ρ) (c : J → ℂ) (L : J → (E →L[ℂ] E)) (v : J → E)
    (h : ∀ g, ∑ j, c j • L j (ρ g (v j)) = 0) : ∑ j, c j • L j (T (v j)) = 0 := by
  apply ext_inner_left ℂ
  intro z
  have key (S : E →L[ℂ] E) (j : J) :
      ⟪z, c j • L j (S (v j))⟫_ℂ = ⟪star (c j) • (L j).adjoint z, S (v j)⟫_ℂ := by
    rw [inner_smul_right, inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    simp
  rw [inner_zero_right, inner_sum]
  simp only [key T]
  refine hT J v (fun j => star (c j) • (L j).adjoint z) fun g => ?_
  simp only [← key (ρ g)]
  rw [← inner_sum, h g, inner_zero_right]

private theorem prod_ofFn_update' {M : Type*} [Monoid M] {r : ℕ}
    (f : Fin r → M) (i : Fin r) (x : M) :
    (List.ofFn (Function.update f i x)).prod =
      ((List.ofFn f).take i.val).prod * x * ((List.ofFn f).drop (i.val + 1)).prod := by
  simp [List.ofFn_eq_map, (List.nodup_finRange r).map_update, List.prod_set, i.isLt]

omit [CompleteSpace E] in
private theorem prod_ofFn_replace' {r : ℕ} (L M : Fin r → (E →L[ℂ] E)) (u : Equiv.Perm (Fin r))
    (w : Fin r → (E →L[ℂ] E)) (i : Fin r) (T : E →L[ℂ] E) :
    (List.ofFn fun k => L k * Function.update w i T (u k) * M k).prod =
      (((List.ofFn fun k => L k * w (u k) * M k).take (u.symm i).val).prod * L (u.symm i)) * T *
        (M (u.symm i) * ((List.ofFn fun k => L k * w (u k) * M k).drop
          ((u.symm i).val + 1)).prod) := by
  have hfun : (fun k => L k * Function.update w i T (u k) * M k) =
      Function.update (fun k => L k * w (u k) * M k) (u.symm i)
        (L (u.symm i) * T * M (u.symm i)) := by
    funext k
    rw [Function.update_apply_equiv_apply]
    by_cases hk : k = u.symm i
    · simp [hk]
    · simp [Function.update_of_ne hk]
  rw [hfun, prod_ofFn_update']
  simp only [mul_assoc]

/-- Signed sums of ordered products of compressed group operators: an identity holding for all
group elements holds for all operators of `coefficientClosure ρ`. -/
theorem sum_prod_eq_zero_of_coefficientClosure {J : Type} [Fintype J] {r : ℕ}
    (c : J → ℂ) (u : J → Equiv.Perm (Fin r)) (L M : J → Fin r → (E →L[ℂ] E))
    (h : ∀ g : Fin r → G,
      ∑ j, c j • (List.ofFn fun k => L j k * ρ (g (u j k)) * M j k).prod = 0)
    (X : Fin r → (E →L[ℂ] E)) (hX : ∀ k, X k ∈ coefficientClosure ρ) :
    ∑ j, c j • (List.ofFn fun k => L j k * X (u j k) * M j k).prod = 0 := by
  classical
  let p (w : Fin r → (E →L[ℂ] E)) : E →L[ℂ] E :=
    ∑ j, c j • (List.ofFn fun k => L j k * w (u j k) * M j k).prod
  suffices hsub : ∀ s : Finset (Fin r), ∀ w : Fin r → (E →L[ℂ] E),
      (∀ k, w k ∈ coefficientClosure ρ) →
      (∀ k, k ∉ s → ∃ g, w k = ρ g) → p w = 0 by
    exact hsub Finset.univ X hX (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w _ hw
    choose g hg using fun k => hw k (Finset.notMem_empty k)
    have e : w = fun k => ρ (g k) := funext hg
    rw [e]
    exact h g
  | @insert i s his ih =>
    intro w hwc hw
    have hg (g : G) : p (Function.update w i (ρ g)) = 0 := by
      apply ih
      · intro k
        by_cases e : k = i
        · subst k
          rw [Function.update_self]
          exact map_mem_coefficientClosure ρ g
        · rw [Function.update_of_ne e]
          exact hwc k
      · intro k hk
        by_cases e : k = i
        · subst k
          exact ⟨g, Function.update_self i (ρ g) w⟩
        · rw [Function.update_of_ne e]
          exact hw k (by simp [e, hk])
    ext z
    let k (j : J) := (u j).symm i
    let f (j : J) := List.ofFn fun l => L j l * w (u j l) * M j l
    let P (j : J) := ((f j).take (k j).val).prod * L j (k j)
    let v (j : J) := (M j (k j) * ((f j).drop ((k j).val + 1)).prod) z
    have he (T : E →L[ℂ] E) : p (Function.update w i T) z = ∑ j, c j • P j (T (v j)) := by
      simp only [p, sum_apply, smul_apply,
        prod_ofFn_replace', mul_apply_eq_comp]
      rfl
    have hs (g : G) : ∑ j, c j • P j (ρ g (v j)) = 0 := by
      rw [← he, hg]
      rfl
    change p w z = 0
    calc
      p w z = p (Function.update w i (w i)) z := by rw [Function.update_eq_self]
      _ = ∑ j, c j • P j (w i (v j)) := he (w i)
      _ = 0 := sum_smul_apply_eq_zero_of_mem_coefficientClosure ρ (hwc i) c P v hs

set_option maxHeartbeats 600000 in
/-- The compressed alternating identity passes from group operators to operators of
`coefficientClosure ρ`. -/
theorem interleavedAlternation_corner_eq_zero_of_coefficientClosure {r : ℕ} (P Q : E →L[ℂ] E)
    (h : ∀ a b : Fin r → G,
      interleavedAlternation (fun i => P * ρ (b i) * Q) (fun i => P * ρ (a i) * Q) = 0)
    (X Y : Fin r → (E →L[ℂ] E)) (hX : ∀ i, X i ∈ coefficientClosure ρ)
    (hY : ∀ i, Y i ∈ coefficientClosure ρ) :
    interleavedAlternation (fun i => P * Y i * Q) (fun i => P * X i * Q) = 0 := by
  let c (σ : Equiv.Perm (Fin r)) : ℂ := (Equiv.Perm.sign σ : ℤ)
  have hx (b : Fin r → G) :
      interleavedAlternation (fun i => P * ρ (b i) * Q) (fun i => P * X i * Q) = 0 := by
    have he (A : Fin r → (E →L[ℂ] E)) :
        interleavedAlternation (fun i => P * ρ (b i) * Q) (fun i => P * A i * Q) =
          ∑ σ, c σ • (List.ofFn fun i => P * A (σ i) * (Q * (P * ρ (b i) * Q))).prod := by
      simp [interleavedAlternation_apply, c, Units.smul_def, Int.cast_smul_eq_zsmul, mul_assoc]
    rw [he]
    refine sum_prod_eq_zero_of_coefficientClosure ρ c id (fun _ _ => P)
      (fun _ i => Q * (P * ρ (b i) * Q)) (fun a => ?_) X hX
    simp only [id_eq]
    rw [← he (fun i => ρ (a i))]
    exact h a b
  have he (B : Fin r → (E →L[ℂ] E)) :
      interleavedAlternation (fun i => P * B i * Q) (fun i => P * X i * Q) =
        ∑ σ : Equiv.Perm (Fin r),
          c σ • (List.ofFn fun i => (P * X (σ i) * Q * P) * B i * Q).prod := by
    simp [interleavedAlternation_apply, c, Units.smul_def, Int.cast_smul_eq_zsmul, mul_assoc]
  rw [he]
  refine sum_prod_eq_zero_of_coefficientClosure ρ c (fun _ => 1)
    (fun σ i => P * X (σ i) * Q * P) (fun _ _ => Q) (fun b => ?_) Y hY
  simp only [Equiv.Perm.coe_one, id_eq]
  rw [← he (fun i => ρ (b i))]
  exact hx b

/-- Integrated operators `x ↦ ∫ w(a) • ρ(p a) x dm(a)` lie in `coefficientClosure ρ`. -/
theorem mem_coefficientClosure_of_integral {X : Type*} [MeasurableSpace X] (m : Measure X)
    (w : X → ℂ) (p : X → G) (A : E →L[ℂ] E) (hA : ∀ x, A x = ∫ a, w a • ρ (p a) x ∂m)
    (hint : ∀ x, Integrable (fun a => w a • ρ (p a) x) m) : A ∈ coefficientClosure ρ := by
  intro J _ x y h
  calc
    ∑ j, ⟪y j, A (x j)⟫_ℂ = ∑ j, ∫ a, ⟪y j, w a • ρ (p a) (x j)⟫_ℂ ∂m := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA, integral_inner (hint (x j)) (y j)]
    _ = ∫ a, ∑ j, ⟪y j, w a • ρ (p a) (x j)⟫_ℂ ∂m :=
      (integral_finsetSum _ fun j _ => (hint (x j)).const_inner (y j)).symm
    _ = 0 := by
      simp only [inner_smul_right, ← Finset.mul_sum, h, mul_zero, integral_zero]

end Closure

section Continuity

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A representation by inner-product-preserving operators with continuous orbit maps is
jointly continuous. -/
theorem continuous_action_of_inner_preserving (ρ : G →* (E →L[ℂ] E))
    (hu : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (hc : ∀ x, Continuous fun g => ρ g x) :
    Continuous fun p : G × E => ρ p.1 p.2 := by
  have hnorm (g : G) (z : E) : ‖ρ g z‖ = ‖z‖ := by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hu]
  rw [continuous_iff_continuousAt]
  rintro ⟨g0, x0⟩
  have h1 : Tendsto (fun p : G × E => ‖p.2 - x0‖ + ‖ρ p.1 x0 - ρ g0 x0‖) (𝓝 (g0, x0))
      (𝓝 0) := by
    have a : Tendsto (fun p : G × E => ‖p.2 - x0‖) (𝓝 (g0, x0)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.tendsto (g0, x0))
    have b : Tendsto (fun p : G × E => ‖ρ p.1 x0 - ρ g0 x0‖) (𝓝 (g0, x0)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (((hc x0).comp continuous_fst).tendsto (g0, x0))
    simpa using a.add b
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) h1
  calc
    ‖ρ p.1 p.2 - ρ (g0, x0).1 (g0, x0).2‖ = ‖ρ p.1 (p.2 - x0) + (ρ p.1 x0 - ρ g0 x0)‖ := by
      rw [map_sub]
      congr 1
      abel
    _ ≤ ‖ρ p.1 (p.2 - x0)‖ + ‖ρ p.1 x0 - ρ g0 x0‖ := norm_add_le _ _
    _ = ‖p.2 - x0‖ + ‖ρ p.1 x0 - ρ g0 x0‖ := by rw [hnorm]

end Continuity

end Langlands.Archimedean
