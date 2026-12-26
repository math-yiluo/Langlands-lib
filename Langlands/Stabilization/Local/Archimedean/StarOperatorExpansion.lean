import Langlands.Stabilization.Local.Archimedean.ArthurOperator
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Expanding `∂_{S,⋆}` in the operators `∂_U` with polynomial coefficients

Let `U ⊆ ℝⁿ` be open and `w = (w_i)_{i ∈ ι}` smooth functions on `U` whose partial derivatives
`∂_{eⱼ} w_i` are polynomials in the `w_i`, and let `D` be a function on `U` with
`½ (∂D/∂vⱼ) / D` a polynomial in the `w_i`. Then every operator `∂_{S,⋆}` agrees on smooth
functions on `U` with a finite sum `∑ q_k(w) ∂^k` of monomial operators `∂^k` with coefficients
polynomials `q_k` in the `w_i`, independent of the function. -/

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped ContDiff

namespace Langlands.Stabilization.Local.Archimedean.TwistedTorus

variable {n : ℕ}

section Calculus

theorem torusPartial_congr {f g : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n)}
    (h : f =ᶠ[𝓝 v] g) (j : Fin n) : torusPartial j f v = torusPartial j g v := by
  simp only [torusPartial, euclideanPartial, h.fderiv_eq]

theorem torusPartial_const (c : ℂ) (j : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    torusPartial j (fun _ => c) v = 0 := by
  simp [torusPartial, euclideanPartial]

theorem torusPartial_add {f g : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) (j : Fin n) :
    torusPartial j (fun x => f x + g x) v = torusPartial j f v + torusPartial j g v := by
  simp only [torusPartial, euclideanPartial]
  rw [show (fun x => f x + g x) = f + g from rfl, fderiv_add hf hg,
    add_apply]
  ring

theorem torusPartial_mul {f g : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) (j : Fin n) :
    torusPartial j (fun x => f x * g x) v = torusPartial j f v * g v + f v * torusPartial j g v := by
  simp only [torusPartial, euclideanPartial]
  rw [show (fun x => f x * g x) = f * g from rfl, fderiv_mul hf hg,
    add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  ring

variable {U : Set (EuclideanSpace ℝ (Fin n))}

theorem differentiableAt_of_contDiffOn (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ U) :
    DifferentiableAt ℝ f v :=
  (hf.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)

theorem contDiffOn_torusPartial (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) : ContDiffOn ℝ ∞ (torusPartial j f) U := by
  have h := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2
  show ContDiffOn ℝ ∞ (fun x => -(fderiv ℝ f x (EuclideanSpace.single j 1))) U
  exact (h.clm_apply contDiffOn_const).neg

theorem contDiffOn_iterate_torusPartial (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) (a : ℕ) :
    ContDiffOn ℝ ∞ ((torusPartial j)^[a] f) U := by
  induction a with
  | zero => exact hf
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_torusPartial hU ih j

end Calculus

section Fold

/-- `∂^k` along the indices of a list `l`: `(l.foldr …)`, with `∂_{eⱼ}^{kⱼ}` for `j ∈ l`. For
`l = [0, …, n-1]` this is `operatorMonomial torusPartial k`. -/
def torusFold (l : List (Fin n)) (k : Fin n →₀ ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  l.foldr (fun j ψ => (torusPartial j)^[k j] ψ) φ

theorem torusFold_cons (j : Fin n) (l : List (Fin n)) (k : Fin n →₀ ℕ)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    torusFold (j :: l) k φ = (torusPartial j)^[k j] (torusFold l k φ) := rfl

theorem torusFold_finRange (k : Fin n →₀ ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    torusFold (List.finRange n) k φ = operatorMonomial torusPartial k φ := rfl

theorem torusFold_congr {l : List (Fin n)} {k k' : Fin n →₀ ℕ} (h : ∀ j ∈ l, k j = k' j)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) : torusFold l k φ = torusFold l k' φ := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [torusFold_cons, torusFold_cons, h j (by simp),
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem torusFold_add_single {j : Fin n} {l : List (Fin n)} (hj : j ∉ l) (k : Fin n →₀ ℕ)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) :
    torusFold (j :: l) (k + Finsupp.single j 1) φ = torusPartial j (torusFold (j :: l) k φ) := by
  rw [torusFold_cons, torusFold_cons, Finsupp.add_apply, Finsupp.single_eq_same,
    Function.iterate_succ_apply']
  congr 2
  refine torusFold_congr (fun i hi => ?_) φ
  have hij : i ≠ j := ne_of_mem_of_not_mem hi hj
  simp [hij.symm]

theorem torusFold_erase {j : Fin n} {l : List (Fin n)} (hj : j ∉ l) (k : Fin n →₀ ℕ)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) : torusFold (j :: l) (k.erase j) φ = torusFold l k φ := by
  rw [torusFold_cons, Finsupp.erase_same, Function.iterate_zero_apply]
  refine torusFold_congr (fun i hi => ?_) φ
  exact Finsupp.erase_ne (ne_of_mem_of_not_mem hi hj)

theorem contDiffOn_torusFold {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiffOn ℝ ∞ φ U) (l : List (Fin n))
    (k : Fin n →₀ ℕ) : ContDiffOn ℝ ∞ (torusFold l k φ) U := by
  induction l with
  | nil => exact hφ
  | cons j l ih =>
    rw [torusFold_cons]
    exact contDiffOn_iterate_torusPartial hU ih j (k j)

end Fold

section Polynomials

variable {ι : Type*} {U : Set (EuclideanSpace ℝ (Fin n))} (w : EuclideanSpace ℝ (Fin n) → ι → ℂ)

theorem contDiffOn_eval (hw : ∀ i, ContDiffOn ℝ ∞ (fun x => w x i) U) (q : MvPolynomial ι ℂ) :
    ContDiffOn ℝ ∞ (fun x => MvPolynomial.eval (w x) q) U := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact contDiffOn_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hw i)

/-- If the partials of the `w_i` are the polynomials `dw j i` in the `w_i`, the partial of `q(w)`
is `(δⱼ q)(w)` for the derivation `δⱼ` of the polynomial ring with `δⱼ Xᵢ = dw j i`. -/
theorem torusPartial_eval (hU : IsOpen U) (hw : ∀ i, ContDiffOn ℝ ∞ (fun x => w x i) U)
    (dw : Fin n → ι → MvPolynomial ι ℂ)
    (hdw : ∀ j i, ∀ v ∈ U, torusPartial j (fun x => w x i) v = MvPolynomial.eval (w v) (dw j i))
    (j : Fin n) (q : MvPolynomial ι ℂ) {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ U) :
    torusPartial j (fun x => MvPolynomial.eval (w x) q) v =
      MvPolynomial.eval (w v) (MvPolynomial.mkDerivation ℂ (dw j) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.derivation_C, map_zero]
    exact torusPartial_const a j v
  | add p q hp hq =>
    simp only [map_add]
    rw [torusPartial_add (differentiableAt_of_contDiffOn hU (contDiffOn_eval w hw p) hv)
      (differentiableAt_of_contDiffOn hU (contDiffOn_eval w hw q) hv), hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Derivation.leibniz, MvPolynomial.mkDerivation_X,
      smul_eq_mul, map_add]
    rw [torusPartial_mul (differentiableAt_of_contDiffOn hU (contDiffOn_eval w hw p) hv)
      (differentiableAt_of_contDiffOn hU (hw i) hv), hp, hdw j i v hv]
    ring

theorem eval_bind₁ {κ : Type*} (W : ι → MvPolynomial κ ℂ) (x : κ → ℂ) (q : MvPolynomial ι ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ W q) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (W i)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]

end Polynomials

section Combinations

variable {ι : Type*}

/-- The operator `𝒪` agrees on smooth functions on `U` with `∑ q(w) ∂^k` (the `∂^k` along the
list `l`), over a list of pairs `(k, q)` independent of the function. -/
def IsFoldCombination (U : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ι → ℂ)
    (l : List (Fin n))
    (𝒪 : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ S : List ((Fin n →₀ ℕ) × MvPolynomial ι ℂ), ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiffOn ℝ ∞ φ U → ∀ v ∈ U,
      𝒪 φ v = (S.map fun p => MvPolynomial.eval (w v) p.2 * torusFold l p.1 φ v).sum

variable {U : Set (EuclideanSpace ℝ (Fin n))} {w : EuclideanSpace ℝ (Fin n) → ι → ℂ}
  {l : List (Fin n)}

theorem isFoldCombination_id : IsFoldCombination U w [] fun φ => φ :=
  ⟨[(0, 1)], fun φ _ v _ => by simp [torusFold]⟩

theorem IsFoldCombination.zero : IsFoldCombination U w l fun _ _ => 0 :=
  ⟨[], fun _ _ _ _ => by simp⟩

theorem IsFoldCombination.add
    {𝒪₁ 𝒪₂ : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : IsFoldCombination U w l 𝒪₁) (h₂ : IsFoldCombination U w l 𝒪₂) :
    IsFoldCombination U w l fun φ x => 𝒪₁ φ x + 𝒪₂ φ x := by
  obtain ⟨S₁, h₁⟩ := h₁
  obtain ⟨S₂, h₂⟩ := h₂
  refine ⟨S₁ ++ S₂, fun φ hφ v hv => ?_⟩
  rw [List.map_append, List.sum_append, ← h₁ φ hφ v hv, ← h₂ φ hφ v hv]

theorem IsFoldCombination.const_mul
    {𝒪 : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ} (a : ℂ)
    (h : IsFoldCombination U w l 𝒪) : IsFoldCombination U w l fun φ x => a * 𝒪 φ x := by
  obtain ⟨S, h⟩ := h
  refine ⟨S.map fun p => (p.1, MvPolynomial.C a * p.2), fun φ hφ v hv => ?_⟩
  show a * 𝒪 φ v = _
  rw [h φ hφ v hv, List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, map_mul, MvPolynomial.eval_C, mul_assoc]

theorem IsFoldCombination.sum {α : Type*} (s : Finset α)
    (𝒪 : α → (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (h : ∀ a ∈ s, IsFoldCombination U w l (𝒪 a)) :
    IsFoldCombination U w l fun φ x => ∑ a ∈ s, 𝒪 a φ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsFoldCombination.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem IsFoldCombination.cons {j : Fin n} (hj : j ∉ l)
    {𝒪 : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (h : IsFoldCombination U w l 𝒪) : IsFoldCombination U w (j :: l) 𝒪 := by
  obtain ⟨S, h⟩ := h
  refine ⟨S.map fun p => (p.1.erase j, p.2), fun φ hφ v hv => ?_⟩
  rw [h φ hφ v hv, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, torusFold_erase hj]

variable (hU : IsOpen U) (hw : ∀ i, ContDiffOn ℝ ∞ (fun x => w x i) U)
  (dw : Fin n → ι → MvPolynomial ι ℂ)
  (hdw : ∀ j i, ∀ v ∈ U, torusPartial j (fun x => w x i) v = MvPolynomial.eval (w v) (dw j i))
  (D : EuclideanSpace ℝ (Fin n) → ℂ) (G : Fin n → MvPolynomial ι ℂ)
  (hD : ∀ j, ∀ v ∈ U,
    (1 / 2 : ℂ) * (euclideanPartial j D v / D v) = MvPolynomial.eval (w v) (G j))

include hU hw hdw hD in
/-- `∂_{eⱼ,⋆}` preserves the combinations: `∂_{eⱼ,⋆}(q(w) ∂^k φ) = (δⱼ q + G_j q)(w) ∂^k φ +
q(w) ∂^{k + eⱼ} φ`. -/
theorem IsFoldCombination.star {j : Fin n} (hj : j ∉ l)
    {𝒪 : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (h : IsFoldCombination U w (j :: l) 𝒪) :
    IsFoldCombination U w (j :: l) fun φ => starPartial D j (𝒪 φ) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S.map (fun p => (p.1, MvPolynomial.mkDerivation ℂ (dw j) p.2 + G j * p.2)) ++
    S.map (fun p => (p.1 + Finsupp.single j 1, p.2)), fun φ hφ v hv => ?_⟩
  set t : EuclideanSpace ℝ (Fin n) → (Fin n →₀ ℕ) × MvPolynomial ι ℂ → ℂ :=
    fun x p => MvPolynomial.eval (w x) p.2 * torusFold (j :: l) p.1 φ x with ht
  have hev : 𝒪 φ =ᶠ[𝓝 v] fun x => (S.map (t x)).sum :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hv) fun x hx => hS φ hφ x hx
  have hstar : starPartial D j (𝒪 φ) v =
      torusPartial j (𝒪 φ) v + MvPolynomial.eval (w v) (G j) * 𝒪 φ v := by
    rw [← hD j v hv]
    simp only [starPartial, torusPartial]
  have hdiff : ∀ p : (Fin n →₀ ℕ) × MvPolynomial ι ℂ, DifferentiableAt ℝ (fun x => t x p) v :=
    fun p => (differentiableAt_of_contDiffOn hU (contDiffOn_eval w hw p.2) hv).mul
      (differentiableAt_of_contDiffOn hU (contDiffOn_torusFold hU hφ (j :: l) p.1) hv)
  have hterm : ∀ p : (Fin n →₀ ℕ) × MvPolynomial ι ℂ,
      torusPartial j (fun x => t x p) v + MvPolynomial.eval (w v) (G j) * t v p =
        t v (p.1, MvPolynomial.mkDerivation ℂ (dw j) p.2 + G j * p.2) +
          t v (p.1 + Finsupp.single j 1, p.2) := by
    intro p
    simp only [ht]
    rw [torusPartial_mul (differentiableAt_of_contDiffOn hU (contDiffOn_eval w hw p.2) hv)
      (differentiableAt_of_contDiffOn hU (contDiffOn_torusFold hU hφ (j :: l) p.1) hv),
      torusPartial_eval w hU hw dw hdw j p.2 hv, torusFold_add_single hj, map_add, map_mul]
    ring
  have key : ∀ T : List ((Fin n →₀ ℕ) × MvPolynomial ι ℂ),
      DifferentiableAt ℝ (fun x => (T.map (t x)).sum) v ∧
      torusPartial j (fun x => (T.map (t x)).sum) v +
          MvPolynomial.eval (w v) (G j) * (T.map (t v)).sum =
        ((T.map fun p => (p.1, MvPolynomial.mkDerivation ℂ (dw j) p.2 + G j * p.2)).map
            (t v)).sum +
          ((T.map fun p => (p.1 + Finsupp.single j 1, p.2)).map (t v)).sum := by
    intro T
    induction T with
    | nil =>
      simp only [List.map_nil, List.sum_nil, mul_zero, add_zero]
      exact ⟨differentiableAt_const _, torusPartial_const 0 j v⟩
    | cons p T ih =>
      simp only [List.map_cons, List.sum_cons]
      refine ⟨(hdiff p).add ih.1, ?_⟩
      rw [torusPartial_add (hdiff p) ih.1]
      have h2 := ih.2
      have h3 := hterm p
      linear_combination h2 + h3
  show starPartial D j (𝒪 φ) v = _
  rw [hstar, torusPartial_congr hev, hS φ hφ v hv, (key S).2, List.map_append, List.sum_append]

include hU hw hdw hD in
theorem IsFoldCombination.iterate_star {j : Fin n} (hj : j ∉ l)
    {𝒪 : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (h : IsFoldCombination U w (j :: l) 𝒪) (a : ℕ) :
    IsFoldCombination U w (j :: l) fun φ => (starPartial D j)^[a] (𝒪 φ) := by
  induction a with
  | zero => exact h
  | succ a ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.star hU hw dw hdw D G hD hj

include hU hw hdw hD in
theorem isFoldCombination_foldr_starPartial (l : List (Fin n)) (hl : l.Nodup)
    (m : Fin n →₀ ℕ) :
    IsFoldCombination U w l fun φ => l.foldr (fun j ψ => (starPartial D j)^[m j] ψ) φ := by
  induction l with
  | nil => exact isFoldCombination_id
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    exact ((ih hl.2).cons hl.1).iterate_star hU hw dw hdw D G hD hl.1 (m j)

include hU hw hdw hD in
/-- Every `∂_{S,⋆}` is a combination `∑ q(w) ∂^k` on `U`. -/
theorem isFoldCombination_starOperator {H : Type*} [AddCommGroup H] [Module ℂ H]
    (e : Module.Basis (Fin n) ℂ H) (S : SymmetricAlgebra ℂ H) :
    IsFoldCombination U w (List.finRange n) fun φ => starOperator e D S φ := by
  have h := IsFoldCombination.sum (U := U) (w := w) (l := List.finRange n)
    (SymmetricAlgebra.equivMvPolynomial e S).support
    (fun m φ x => (SymmetricAlgebra.equivMvPolynomial e S).coeff m *
      operatorMonomial (starPartial D) m φ x)
    (fun m _ => (isFoldCombination_foldr_starPartial hU hw dw hdw D G hD (List.finRange n)
      (List.nodup_finRange n) m).const_mul _)
  exact h

end Combinations

section Expansion

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

theorem operatorPolynomial_eq_sum_of_subset
    (D : Fin n → (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (P : MvPolynomial (Fin n) ℂ) (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) {s : Finset (Fin n →₀ ℕ)} (hs : P.support ⊆ s) :
    operatorPolynomial D P φ x = ∑ m ∈ s, P.coeff m * operatorMonomial D m φ x := by
  unfold operatorPolynomial
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

/-- `P ↦ (P(D) φ)(x)` is linear. -/
def operatorPolynomialₗ
    (D : Fin n → (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun P := operatorPolynomial D P φ x
  map_add' P Q := by
    classical
    rw [operatorPolynomial_eq_sum_of_subset D (P + Q) φ x MvPolynomial.support_add,
      operatorPolynomial_eq_sum_of_subset D P φ x Finset.subset_union_left,
      operatorPolynomial_eq_sum_of_subset D Q φ x Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [add_mul]
  map_smul' a P := by
    rw [operatorPolynomial_eq_sum_of_subset D (a • P) φ x MvPolynomial.support_smul,
      RingHom.id_apply, smul_eq_mul, operatorPolynomial, Finset.mul_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

theorem torusOperator_eq_operatorPolynomialₗ (e : Module.Basis (Fin n) ℂ H)
    (U : SymmetricAlgebra ℂ H) (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    torusOperator e U φ x =
      operatorPolynomialₗ torusPartial φ x (SymmetricAlgebra.equivMvPolynomial e U) := rfl

/-- The monomial operator `∂^k` is `∂_U` for the monomial `U = e^k` of `Sym(𝔥)`. -/
theorem torusOperator_monomial (e : Module.Basis (Fin n) ℂ H) (k : Fin n →₀ ℕ)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    torusOperator e ((SymmetricAlgebra.equivMvPolynomial e).symm (MvPolynomial.monomial k 1))
      φ x = operatorMonomial torusPartial k φ x := by
  unfold torusOperator
  rw [AlgEquiv.apply_symm_apply,
    operatorPolynomial_eq_sum_of_subset _ _ φ x MvPolynomial.support_monomial_subset,
    Finset.sum_singleton]
  simp [MvPolynomial.coeff_monomial]

/-- `∂_M = ∑_u (B.repr M)_u ∂_{B_u}` for a basis `B` of `Sym(𝔥)`. -/
theorem torusOperator_eq_sum_basis (e : Module.Basis (Fin n) ℂ H) {ιB : Type*}
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H)) (M : SymmetricAlgebra ℂ H)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    torusOperator e M φ x = ∑ u ∈ (B.repr M).support, B.repr M u * torusOperator e (B u) φ x := by
  set Θ : SymmetricAlgebra ℂ H →ₗ[ℂ] ℂ := (operatorPolynomialₗ torusPartial φ x).comp
    (SymmetricAlgebra.equivMvPolynomial e).toLinearMap with hΘ
  have h : ∀ M', torusOperator e M' φ x = Θ M' := fun M' => rfl
  rw [h]
  conv_lhs => rw [← B.linearCombination_repr M]
  rw [Finsupp.linearCombination_apply, map_finsuppSum]
  simp only [Finsupp.sum, map_smul, smul_eq_mul, h]

/-- A combination `∑ q(w) ∂^k` over `[0, …, n-1]` is a finite sum `∑_u q'_u(w) ∂_{B_u}`. -/
theorem exists_sum_basis_of_list {ι : Type*} (e : Module.Basis (Fin n) ℂ H) {ιB : Type*}
    (B : Module.Basis ιB ℂ (SymmetricAlgebra ℂ H))
    (S : List ((Fin n →₀ ℕ) × MvPolynomial ι ℂ)) :
    ∃ (s : Finset ιB) (p : ιB → MvPolynomial ι ℂ), ∀ (y : ι → ℂ)
      (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)),
      (S.map fun q => MvPolynomial.eval y q.2 *
          torusFold (List.finRange n) q.1 φ x).sum =
        ∑ u ∈ s, MvPolynomial.eval y (p u) * torusOperator e (B u) φ x := by
  classical
  induction S with
  | nil => exact ⟨∅, fun _ => 0, fun _ _ _ => by simp⟩
  | cons q S ih =>
    obtain ⟨s, p, hp⟩ := ih
    set r := B.repr ((SymmetricAlgebra.equivMvPolynomial e).symm (MvPolynomial.monomial q.1 1))
      with hr
    refine ⟨s ∪ r.support, fun u => MvPolynomial.C (r u) * q.2 + (if u ∈ s then p u else 0),
      fun y φ x => ?_⟩
    have h1 : torusFold (List.finRange n) q.1 φ x =
        ∑ u ∈ s ∪ r.support, r u * torusOperator e (B u) φ x := by
      rw [torusFold_finRange, ← torusOperator_monomial e q.1 φ x,
        torusOperator_eq_sum_basis e B _ φ x]
      exact Finset.sum_subset Finset.subset_union_right
        (fun u _ hu => by rw [Finsupp.notMem_support_iff.mp hu, zero_mul])
    have h2 : ∑ u ∈ s, MvPolynomial.eval y (p u) * torusOperator e (B u) φ x =
        ∑ u ∈ s ∪ r.support,
          MvPolynomial.eval y (if u ∈ s then p u else 0) * torusOperator e (B u) φ x := by
      apply Finset.sum_subset_zero_on_sdiff Finset.subset_union_left
      · intro u hu
        rw [Finset.mem_sdiff] at hu
        simp [hu.2]
      · intro u hu
        simp [hu]
    rw [List.map_cons, List.sum_cons, hp y φ x, h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_add, map_mul, MvPolynomial.eval_C]
    ring

end Expansion

end Langlands.Stabilization.Local.Archimedean.TwistedTorus
