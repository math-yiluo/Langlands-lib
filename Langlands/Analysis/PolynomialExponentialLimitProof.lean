import Langlands.Analysis.PolynomialExponentialLimitLoose
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Sequences

/-! # Lapid's Lemma 1: pointwise limits of polynomial exponential functions

Proof of `Langlands.Analysis.PolynomialExponentialLimitStatement` (Lapid 2011, Lemma 1, p.316).

For a sequence with one fixed shape (number of exponents and degree bounds) whose exponents
converge pointwise:

* `tendsto_line`: convergence at finitely many sampling points of a line gives convergence on the
  whole line, to an explicit solution of the limiting bidiagonal system;
* `exists_tendsto_everywhere`: convergence on a nonempty open set gives convergence everywhere;
* `mem_loose_of_tendsto`: an everywhere limit is loose (induction on the dimension, by sampling
  along one coordinate direction);
* `isPolyExpWithin_of_tendsto`: an everywhere limit lies in `PE_{≤ N}` with exponents among the
  limit exponents, `N = ∑ₖ (dₖ + 1)` (comparison along rays in generic directions).

The general case extracts such a subsequence by finiteness of the shapes and compactness of the
exponent set (`exists_subseq`), and full convergence follows because two limits agree on the open
set (`eq_zero_of_eqOn_open`). -/

noncomputable section

open Filter Topology Polynomial

set_option autoImplicit false

namespace Langlands.Analysis.PolyExpLimit

open Langlands.Global (polynomialFunctions polynomialFunctions_comp_linear)

/-! ### Fixed shape: limits along lines -/

section Lines

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Limits along a line.** Let `lam j k (w) → mu k (w)` and `deg P j k ≤ d k`. Let `L` be a left
inverse of the sampling operator at a finite set `S` for the roots of the shape `d` with values
`mu k w`. If `∑ₖ P j k e^{lam j k}` converges at the points `x + s w`, `s ∈ S`, to `g s`, then it
converges at every point `x + t w` of the line, to `sol N (roots) (L (g|S)) t`. -/
theorem tendsto_line {m : ℕ} (d : Fin m → ℕ) (lam : ℕ → Fin m → V →ₗ[ℝ] ℂ)
    (mu : Fin m → V →ₗ[ℝ] ℂ) (P : ℕ → Fin m → V → ℂ)
    (hP : ∀ j k, P j k ∈ polynomialFunctions V (d k)) (x w : V)
    (hlam : ∀ k, Tendsto (fun j => lam j k w) atTop (𝓝 (mu k w)))
    {S : Finset ℝ} (L : (S → ℂ) →L[ℂ] (Fin (∑ k, (d k + 1)) → ℂ))
    (hL : L ∘L sample _ (shapeRoots d fun k => mu k w) S = ContinuousLinearMap.id ℂ _)
    (g : ℝ → ℂ)
    (hg : ∀ s ∈ S, Tendsto (fun j => ∑ k, P j k (x + s • w) * Complex.exp (lam j k (x + s • w)))
      atTop (𝓝 (g s))) (t : ℝ) :
    Tendsto (fun j => ∑ k, P j k (x + t • w) * Complex.exp (lam j k (x + t • w))) atTop
      (𝓝 (sol _ (shapeRoots d fun k => mu k w) (L fun s => g s) t)) := by
  choose Y hY using fun j => exists_line_sol_shape d (lam j) (P j) (hP j) x w
  have hr : Tendsto (fun j => shapeRoots d fun k => lam j k w) atTop
      (𝓝 (shapeRoots d fun k => mu k w)) :=
    ((continuous_shapeRoots d).tendsto _).comp (tendsto_pi_nhds.mpr hlam)
  have hYlim : Tendsto Y atTop (𝓝 (L fun s => g s)) := by
    refine tendsto_of_sample hr L hL (tendsto_pi_nhds.mpr fun s => ?_)
    simp only [sample_apply, ← hY]
    exact hg s s.2
  have := ((continuous_sol (∑ k, (d k + 1))).tendsto
    ((shapeRoots d fun k => mu k w), (L fun s => g s), t)).comp
      (hr.prodMk_nhds (hYlim.prodMk_nhds tendsto_const_nhds))
  exact this.congr fun j => (hY j t).symm

end Lines

/-- **Convergence everywhere.** On a real normed space, if a fixed-shape sequence with pointwise
converging exponents converges on a nonempty open set, then it converges at every point. -/
theorem exists_tendsto_everywhere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (d : Fin m → ℕ) (lam : ℕ → Fin m → E →ₗ[ℝ] ℂ) (mu : Fin m → E →ₗ[ℝ] ℂ)
    (hlam : ∀ k v, Tendsto (fun j => lam j k v) atTop (𝓝 (mu k v)))
    (P : ℕ → Fin m → E → ℂ) (hP : ∀ j k, P j k ∈ polynomialFunctions E (d k))
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty) (g : E → ℂ)
    (hg : ∀ v ∈ U, Tendsto (fun j => ∑ k, P j k v * Complex.exp (lam j k v)) atTop (𝓝 (g v))) :
    ∃ G : E → ℂ, ∀ x,
      Tendsto (fun j => ∑ k, P j k x * Complex.exp (lam j k x)) atTop (𝓝 (G x)) := by
  suffices h : ∀ x, ∃ y,
      Tendsto (fun j => ∑ k, P j k x * Complex.exp (lam j k x)) atTop (𝓝 y) by
    choose G hG using h
    exact ⟨G, hG⟩
  intro x
  obtain ⟨v, hv⟩ := hne
  have hcont : Continuous fun t : ℝ => v + t • (x - v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨S, hSI, hS⟩ := exists_sample (∑ k, (d k + 1)) (shapeRoots d fun k => mu k (x - v))
    (hU.preimage hcont) ⟨0, by simpa using hv⟩
  obtain ⟨L, hL⟩ := exists_leftInverse_sample _ _ S hS
  have := tendsto_line d lam mu P hP v (x - v) (fun k => hlam k (x - v)) L hL
    (fun s => g (v + s • (x - v))) (fun s hs => hg _ (hSI hs)) 1
  rw [one_smul, add_sub_cancel] at this
  exact ⟨_, this⟩

/-! ### Fixed shape: the limit is loose -/

/-- **The limit is loose.** For a finite-dimensional real vector space of dimension `n`, an
everywhere limit of a fixed-shape sequence with pointwise converging exponents is loose. -/
theorem mem_loose_of_tendsto_aux (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ V = n → ∀ {m : ℕ} (d : Fin m → ℕ) (lam : ℕ → Fin m → V →ₗ[ℝ] ℂ)
    (mu : Fin m → V →ₗ[ℝ] ℂ), (∀ k v, Tendsto (fun j => lam j k v) atTop (𝓝 (mu k v))) →
    ∀ (P : ℕ → Fin m → V → ℂ), (∀ j k, P j k ∈ polynomialFunctions V (d k)) →
    ∀ G : V → ℂ,
      (∀ x, Tendsto (fun j => ∑ k, P j k x * Complex.exp (lam j k x)) atTop (𝓝 (G x))) →
    G ∈ loose V := by
  induction n with
  | zero =>
    intro V _ _ _ hV m d lam mu hlam P hP G hG
    have h0 := finrank_zero_iff_forall_zero.mp hV
    have hGc : G = fun _ => G 0 := funext fun x => by rw [h0 x]
    rw [hGc]
    exact const_mem_loose _
  | succ n ih =>
    intro V _ _ _ hV m d lam mu hlam P hP G hG
    have hrank : Module.finrank ℝ V = Module.finrank ℝ ((Fin n → ℝ) × ℝ) := by
      rw [hV, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    let e : V ≃ₗ[ℝ] (Fin n → ℝ) × ℝ := LinearEquiv.ofFinrankEq V ((Fin n → ℝ) × ℝ) hrank
    let ι : (Fin n → ℝ) →ₗ[ℝ] V := e.symm.toLinearMap ∘ₗ LinearMap.inl ℝ (Fin n → ℝ) ℝ
    let b : V := e.symm (0, 1)
    have hdecomp : ∀ v : V, ι (e v).1 + (e v).2 • b = v := by
      intro v
      apply e.injective
      simp only [ι, b, LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_coe, map_add,
        map_smul, LinearEquiv.apply_symm_apply]
      ext <;> simp
    obtain ⟨S, -, hS⟩ := exists_sample (∑ k, (d k + 1)) (shapeRoots d fun k => mu k b)
      isOpen_univ Set.univ_nonempty
    obtain ⟨L, hL⟩ := exists_leftInverse_sample _ _ S hS
    have hslice : ∀ s : ℝ, (fun x' => G (ι x' + s • b)) ∈ loose (Fin n → ℝ) := by
      intro s
      refine ih (Fin n → ℝ) (Module.finrank_fin_fun ℝ) d (fun j k => (lam j k).comp ι)
        (fun k => (mu k).comp ι) (fun k x' => hlam k (ι x'))
        (fun j k x' => P j k (ι x' + s • b) * Complex.exp (lam j k (s • b))) (fun j k => ?_) _
        (fun x' => ?_)
      · have h1 := polynomialFunctions_comp_linear ι (pol_translate (hP j k) (s • b))
        have := (polynomialFunctions (Fin n → ℝ) (d k)).smul_mem
          (Complex.exp (lam j k (s • b))) h1
        convert this using 1
        funext x'
        simp [mul_comm]
      · refine (hG (ι x' + s • b)).congr fun j => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [LinearMap.comp_apply, map_add, Complex.exp_add]
        ring
    have hline : ∀ x' t, G (ι x' + t • b) =
        sol _ (shapeRoots d fun k => mu k b) (L fun s => G (ι x' + (s : ℝ) • b)) t := by
      intro x' t
      exact tendsto_nhds_unique (hG _) (tendsto_line d lam mu P hP (ι x') b (fun k => hlam k b) L hL
        (fun s => G (ι x' + s • b)) (fun s _ => hG _) t)
    have hcoord : ∀ i, (fun x' => (L fun s : S => G (ι x' + (s : ℝ) • b)) i) ∈
        loose (Fin n → ℝ) := by
      intro i
      have : (fun x' => (L fun s : S => G (ι x' + (s : ℝ) • b)) i) =
          ∑ s : S, (L (fun j => if s = j then 1 else 0) i) • (fun x' => G (ι x' + (s : ℝ) • b)) := by
        funext x'
        rw [← ContinuousLinearMap.coe_coe L, LinearMap.pi_apply_eq_sum_univ]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [this]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hslice s)
    have hGsum : G = ∑ i : Fin (∑ k, (d k + 1)),
        (fun x' => (L fun s : S => G (ι x' + (s : ℝ) • b)) i) ∘
            (LinearMap.fst ℝ (Fin n → ℝ) ℝ ∘ₗ e.toLinearMap) *
          (fun t => sol _ (shapeRoots d fun k => mu k b) (Pi.single i 1) t) ∘
            (LinearMap.snd ℝ (Fin n → ℝ) ℝ ∘ₗ e.toLinearMap) := by
      funext v
      conv_lhs => rw [← hdecomp v]
      rw [hline, sol_eq_sum]
      simp only [Finset.sum_apply, Pi.mul_apply, Function.comp_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
    rw [hGsum]
    exact Submodule.sum_mem _ fun i _ => mul_mem_loose (comp_linear_mem_loose (hcoord i) _)
      (comp_linear_mem_loose (sol_mem_loose _ _ _) _)

theorem mem_loose_of_tendsto {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {m : ℕ} (d : Fin m → ℕ) (lam : ℕ → Fin m → V →ₗ[ℝ] ℂ) (mu : Fin m → V →ₗ[ℝ] ℂ)
    (hlam : ∀ k v, Tendsto (fun j => lam j k v) atTop (𝓝 (mu k v)))
    (P : ℕ → Fin m → V → ℂ) (hP : ∀ j k, P j k ∈ polynomialFunctions V (d k)) (G : V → ℂ)
    (hG : ∀ x, Tendsto (fun j => ∑ k, P j k x * Complex.exp (lam j k x)) atTop (𝓝 (G x))) :
    G ∈ loose V :=
  mem_loose_of_tendsto_aux _ V rfl d lam mu hlam P hP G hG

/-! ### Fixed shape: exponents and degrees of the limit -/

section Exponents

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Exponents and degrees of the limit.** A loose everywhere limit of a fixed-shape sequence
with pointwise converging exponents `lam j k → mu k` lies in `PE_{≤ N}` with exponents among the
`mu k`, where `N = ∑ₖ (dₖ + 1)`. -/
theorem isPolyExpWithin_of_tendsto {m : ℕ} (d : Fin m → ℕ) (lam : ℕ → Fin m → V →ₗ[ℝ] ℂ)
    (mu : Fin m → V →ₗ[ℝ] ℂ) (hlam : ∀ k v, Tendsto (fun j => lam j k v) atTop (𝓝 (mu k v)))
    (P : ℕ → Fin m → V → ℂ) (hP : ∀ j k, P j k ∈ polynomialFunctions V (d k))
    (G : V → ℂ) (hGl : G ∈ loose V)
    (hG : ∀ x, Tendsto (fun j => ∑ k, P j k x * Complex.exp (lam j k x)) atTop (𝓝 (G x))) :
    IsPolyExpWithin (Set.range mu) (∑ k, (d k + 1)) G := by
  classical
  obtain ⟨K, M, R, hR, hGv⟩ := exists_repr hGl
  choose H hH hRH using fun κ => exists_homogeneous (hR κ)
  let g : ℕ → V →ₗ[ℝ] ℂ := shapeRoots d mu
  let F : Finset (V →ₗ[ℝ] ℂ) := K ∪ (Finset.range (∑ k, (d k + 1))).image g
  let s : (V →ₗ[ℝ] ℂ) → ℕ := fun κ =>
    ((Finset.range (∑ k, (d k + 1))).filter fun i => g i = κ).card
  have key : ∀ w, (∀ κ ∈ F, ∀ κ' ∈ F, κ w = κ' w → κ = κ') →
      ∀ κ ∈ K, ∀ r ∈ Finset.range (M + 1), s κ ≤ r → H κ r w = 0 := by
    intro w hw κ hκ r hr hsr
    obtain ⟨S, -, hS⟩ := exists_sample (∑ k, (d k + 1)) (shapeRoots d fun k => mu k w)
      isOpen_univ Set.univ_nonempty
    obtain ⟨L, hL⟩ := exists_leftInverse_sample _ _ S hS
    have hray : ∀ t : ℝ, G (t • w) =
        sol _ (shapeRoots d fun k => mu k w) (L fun s => G ((s : ℝ) • w)) t := by
      intro t
      have := tendsto_line d lam mu P hP 0 w (fun k => hlam k w) L hL (fun s => G (s • w))
        (fun s _ => by simpa using hG (s • w)) t
      simp only [zero_add] at this
      exact tendsto_nhds_unique (hG _) this
    let q : (V →ₗ[ℝ] ℂ) → ℂ[X] := fun κ => ∑ r ∈ Finset.range (M + 1), C (H κ r w) * X ^ r
    have hq : ∀ t : ℝ, ev K (fun κ => κ w) q t =
        sol _ (shapeRoots d fun k => mu k w) (L fun s => G ((s : ℝ) • w)) t := by
      intro t
      rw [← hray t, hGv]
      unfold ev
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [hRH κ (t • w), map_smul, Complex.real_smul, mul_comm (t : ℂ) (κ w)]
      congr 1
      simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [homPol_smul (hH κ r) t w]
      ring
    have hT := ev_T_eq_zero_of_eq_sol K (fun κ => κ w) q _ _ _ hq
    have hinj : Set.InjOn (fun κ : V →ₗ[ℝ] ℂ => κ w) K := fun κ hκ κ' hκ' h =>
      hw κ (Finset.mem_union_left _ hκ) κ' (Finset.mem_union_left _ hκ') h
    have hTq := ev_eq_zero_of_forall K (fun κ => κ w) hinj _ hT κ hκ
    have hder := iterate_eq_zero_of_shiftComp
      (fun n => κ w - (shapeRoots d fun k => mu k w) n) (∑ k, (d k + 1)) (q κ) hTq
    have hcount : zeroCount (fun i => κ w - (shapeRoots d fun k => mu k w) i)
        (∑ k, (d k + 1)) = s κ := by
      simp only [zeroCount, s]
      congr 1
      refine Finset.filter_congr fun i hi => ?_
      rw [shapeRoots_comp d mu (fun c => c w) rfl i, sub_eq_zero]
      exact ⟨fun h => hw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hi)) κ
        (Finset.mem_union_left _ hκ) h.symm,
        fun h => (congrArg (fun c : V →ₗ[ℝ] ℂ => c w) h).symm⟩
    rw [hcount] at hder
    have hcoeff : (derivative^[s κ] (q κ)).coeff (r - s κ) = 0 := by rw [hder, coeff_zero]
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hsr, nsmul_eq_mul] at hcoeff
    have hdf : (r.descFactorial (s κ) : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have hqr : (q κ).coeff r = H κ r w := by
      simp [q, hr]
    rw [← hqr]
    exact (mul_eq_zero.mp hcoeff).resolve_left hdf
  have hHzero : ∀ κ ∈ K, ∀ r ∈ Finset.range (M + 1), s κ ≤ r → ∀ w, H κ r w = 0 :=
    fun κ hκ r hr hsr =>
      eq_zero_of_generic (homPol_le_pol r (hH κ r)) F fun w hw => key w hw κ hκ r hr hsr
  have hRpol : ∀ κ ∈ K, R κ ∈ polynomialFunctions V (s κ - 1) := by
    intro κ hκ
    have : R κ = ∑ r ∈ Finset.range (M + 1), H κ r := by
      funext v
      rw [hRH κ v, Finset.sum_apply]
    rw [this]
    refine Submodule.sum_mem _ fun r hr => ?_
    by_cases hsr : s κ ≤ r
    · rw [show H κ r = 0 from funext (hHzero κ hκ r hr hsr)]
      exact zero_mem _
    · exact pol_mono (by omega) (homPol_le_pol r (hH κ r))
  have hRzero : ∀ κ ∈ K, s κ = 0 → ∀ v, R κ v = 0 := by
    intro κ hκ h0 v
    rw [hRH κ v]
    exact Finset.sum_eq_zero fun r hr => hHzero κ hκ r hr (by omega) v
  let K' := K.filter fun κ => 0 < s κ
  have hsum : ∑ κ ∈ K', s κ ≤ ∑ k, (d k + 1) := by
    have hdisj : (K' : Set (V →ₗ[ℝ] ℂ)).PairwiseDisjoint
        fun κ => (Finset.range (∑ k, (d k + 1))).filter fun i => g i = κ := by
      intro κ _ κ' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact hne (h1.symm.trans h2)
    calc ∑ κ ∈ K', s κ
        = (K'.biUnion fun κ => (Finset.range (∑ k, (d k + 1))).filter fun i => g i = κ).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.range (∑ k, (d k + 1))).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun κ _ => Finset.filter_subset _ _)
      _ = ∑ k, (d k + 1) := Finset.card_range _
  refine isPolyExpWithin_of_finset K' (fun κ => s κ - 1) R (fun κ hκ => ?_)
    (fun κ hκ => hRpol κ (Finset.mem_filter.mp hκ).1) ?_ (fun v => ?_)
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hκ).2
    obtain ⟨hiN, hgi⟩ := Finset.mem_filter.mp hi
    obtain ⟨k, hk⟩ := shapeRoots_mem d mu (Finset.mem_range.mp hiN)
    exact ⟨k, hk.symm.trans hgi⟩
  · calc ∑ κ ∈ K', (s κ - 1 + 1) = ∑ κ ∈ K', s κ :=
          Finset.sum_congr rfl fun κ hκ => Nat.sub_add_cancel (Finset.mem_filter.mp hκ).2
      _ ≤ _ := hsum
  · rw [hGv v]
    refine (Finset.sum_filter_of_ne fun κ hκ hne => ?_).symm
    by_contra h0
    exact hne (by rw [hRzero κ hκ (by omega) v, zero_mul])

end Exponents

/-! ### Lapid's Lemma 1 -/

/-- Shapes of length at most `l`: a number `m` of exponents and degree bounds `d k`. -/
abbrev Shape (l : ℕ) := Σ m : Fin (l + 1), Fin m → Fin (l + 1)

/-- `F` is realized with the shape `σ` by exponents in `A`. -/
def Realizes {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set (E →ₗ[ℝ] ℂ)) (l : ℕ)
    (σ : Shape l) (F : E → ℂ) : Prop :=
  ∃ (lam : Fin σ.1 → E →ₗ[ℝ] ℂ) (P : Fin σ.1 → E → ℂ), (∀ k, lam k ∈ A) ∧
    (∀ k, P k ∈ polynomialFunctions E (σ.2 k)) ∧ ∑ k, ((σ.2 k : ℕ) + 1) ≤ l ∧
      ∀ v, F v = ∑ k, P k v * Complex.exp (lam k v)

theorem exists_realizes {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set (E →ₗ[ℝ] ℂ)} {l : ℕ}
    {F : E → ℂ} (hF : IsPolyExpWithin A l F) : ∃ σ : Shape l, Realizes A l σ F := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hFv⟩ := hF
  have hm : m < l + 1 := by
    have : ∑ _k : Fin m, 1 ≤ ∑ k, (d k + 1) :=
      Finset.sum_le_sum fun k _ => Nat.le_add_left 1 (d k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have hdk : ∀ k, d k < l + 1 := fun k => by
    have := Finset.single_le_sum (f := fun k => d k + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    omega
  exact ⟨⟨⟨m, hm⟩, fun k => ⟨d k, hdk k⟩⟩, lam, P, hlam, hP, hd, hFv⟩

/-- **Subsequences.** Under the hypotheses of Lemma 1, a subsequence converges everywhere to a
member of `PE_{≤ l}(A)`. -/
theorem exists_subseq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set (E →ₗ[ℝ] ℂ)} (hA : IsCompact (LinearMap.toContinuousLinearMap '' A)) {l : ℕ}
    {f : ℕ → E → ℂ} (hf : ∀ n, IsPolyExpWithin A l (f n)) {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) {g : E → ℂ} (hg : ∀ v ∈ U, Tendsto (fun n => f n v) atTop (𝓝 (g v))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : E → ℂ, IsPolyExpWithin A l G ∧
      ∀ x, Tendsto (fun n => f (φ n) x) atTop (𝓝 (G x)) := by
  choose σ hσ using fun n => exists_realizes (hf n)
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber σ
  obtain ⟨φ₁, hφ₁, hφ₁y⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hy))
  have hreal : ∀ n, Realizes A l y (f (φ₁ n)) := fun n => (hφ₁y n : σ (φ₁ n) = y) ▸ hσ (φ₁ n)
  choose lam P hlamA hP hd hfv using hreal
  let u : ℕ → Fin y.1 → E →L[ℝ] ℂ := fun n k => LinearMap.toContinuousLinearMap (lam n k)
  obtain ⟨a, ha, φ₂, hφ₂, hua⟩ := (isCompact_univ_pi fun _ : Fin y.1 => hA).tendsto_subseq
    (x := u) fun n k _ => ⟨lam n k, hlamA n k, rfl⟩
  choose mu hmuA hmu using fun k => ha k (Set.mem_univ k)
  have hlam : ∀ k v, Tendsto (fun j => lam (φ₂ j) k v) atTop (𝓝 (mu k v)) := by
    intro k v
    have h1 := ((continuous_eval_const v).tendsto _).comp
      (((continuous_apply k).tendsto _).comp hua)
    rw [← hmu k] at h1
    exact h1
  set d : Fin y.1 → ℕ := fun k => (y.2 k : ℕ)
  have hU' : ∀ v ∈ U, Tendsto (fun j => ∑ k, P (φ₂ j) k v * Complex.exp (lam (φ₂ j) k v))
      atTop (𝓝 (g v)) := fun v hv =>
    (((hg v hv).comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop).congr fun j => hfv (φ₂ j) v
  obtain ⟨G, hG⟩ := exists_tendsto_everywhere d (fun j => lam (φ₂ j)) mu hlam (fun j => P (φ₂ j))
    (fun j => hP (φ₂ j)) hU hne g hU'
  have hGl := mem_loose_of_tendsto d (fun j => lam (φ₂ j)) mu hlam (fun j => P (φ₂ j))
    (fun j => hP (φ₂ j)) G hG
  obtain ⟨m', lam', d', P', hlam', hP', hd', hGv⟩ :=
    isPolyExpWithin_of_tendsto d (fun j => lam (φ₂ j)) mu hlam (fun j => P (φ₂ j))
      (fun j => hP (φ₂ j)) G hGl hG
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, G, ⟨m', lam', d', P', fun k => ?_, hP', hd'.trans (hd 0), hGv⟩,
    fun x => (hG x).congr fun j => (hfv (φ₂ j) x).symm⟩
  obtain ⟨k', hk'⟩ := hlam' k
  rw [← hk']
  exact hmuA k'

/-- **Lapid 2011, Lemma 1 (p.316).** -/
theorem polynomialExponentialLimit : PolynomialExponentialLimitStatement := by
  intro E _ _ _ A hA l f hf U hU hne g hg
  obtain ⟨φ, hφ, G, hGpe, hGt⟩ := exists_subseq hA hf hU hne hg
  have hGU : ∀ v ∈ U, g v = G v := fun v hv =>
    tendsto_nhds_unique ((hg v hv).comp hφ.tendsto_atTop) (hGt v)
  refine ⟨G, hGpe, fun x => ?_, hGU⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, G', hG'pe, hG't⟩ := exists_subseq hA (fun n => hf (ns n)) hU hne
    (fun v hv => (hg v hv).comp hns)
  have hG'U : ∀ v ∈ U, g v = G' v := fun v hv =>
    tendsto_nhds_unique (((hg v hv).comp hns).comp hψ.tendsto_atTop) (hG't v)
  have hdiff : G' - G ∈ loose E :=
    sub_mem (mem_loose_of_isPolyExpWithin hG'pe) (mem_loose_of_isPolyExpWithin hGpe)
  have heq : G' x - G x = 0 := eq_zero_of_eqOn_open hdiff hU hne
    (fun v hv => by simp only [Pi.sub_apply, ← hGU v hv, ← hG'U v hv, sub_self]) x
  refine ⟨ψ, ?_⟩
  rw [← sub_eq_zero.mp heq]
  exact hG't x

end Langlands.Analysis.PolyExpLimit

namespace Langlands.Analysis

/-- **Lapid 2011, Lemma 1 (p.316).** Pointwise limits on a nonempty open set of polynomial
exponential functions with at most `l` exponents in a compact set `A` converge everywhere, to a
polynomial exponential function of the same kind. -/
theorem polynomialExponentialLimit : PolynomialExponentialLimitStatement :=
  PolyExpLimit.polynomialExponentialLimit

end Langlands.Analysis
