import Langlands.Analysis.Meromorphic.IdentityTheorem
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Finite rank of holomorphic families of functions

For a family `g : ι → X → ℂ` of functions on a set `X`, the span of the family has dimension at
most `k` exactly when every `(k + 1) × (k + 1)` matrix `(g (z i) (x j))` has determinant zero
(`det_eq_zero_of_finrank_span_le`, `finrank_span_le_of_forall_det_eq_zero`); the second
direction rests on the existence, for linearly independent functions, of points at which their
matrix of values is invertible (`exists_det_ne_zero_of_linearIndependent`).

For a family `g s` depending holomorphically on `s` in a connected open subset `B` of `ℂⁿ`, if
the span of `g s` is finite-dimensional for all `s` in a nonempty open part of `B`, then it is
finite-dimensional for every `s ∈ B` (`finiteDimensional_span_of_holomorphic_family`). By the
Baire category theorem, the rank is bounded by some `k` on a nonempty open set, and the
determinants of size `k + 1`, holomorphic in `s`, vanish on all of `B` by the identity theorem.
-/

noncomputable section

open Set Filter Topology

set_option autoImplicit false

namespace Langlands.Analysis

section LinearAlgebra

variable {X : Type*}

/-- Linearly independent functions `v₀, …, v_{m-1}` on a set have an invertible matrix of values
`(vᵢ(xⱼ))` at suitable points `x₀, …, x_{m-1}`. -/
theorem exists_det_ne_zero_of_linearIndependent :
    ∀ {m : ℕ} {v : Fin m → X → ℂ}, LinearIndependent ℂ v →
      ∃ x : Fin m → X, (Matrix.of fun i j => v i (x j)).det ≠ 0
  | 0, v, _ => ⟨Fin.elim0, by simp⟩
  | m + 1, v, hv => by
    obtain ⟨x', hx'⟩ := exists_det_ne_zero_of_linearIndependent
      (hv.comp Fin.castSucc (Fin.castSucc_injective m))
    by_contra hall
    push Not at hall
    let C : Fin (m + 1) → ℂ := fun i => (-1) ^ (i + Fin.last m : ℕ) *
      (Matrix.of fun i' j' => v (i.succAbove i') (x' j')).det
    have hsum : ∑ i, C i • v i = 0 := by
      funext y
      have h := hall (Fin.snoc (α := fun _ => X) x' y)
      rw [Matrix.det_succ_column _ (Fin.last m)] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [C, Matrix.of_apply, Fin.snoc_last, Fin.succAbove_last]
      have hsub : (Matrix.of fun i j => v i (Fin.snoc (α := fun _ => X) x' y j)).submatrix
          i.succAbove Fin.castSucc = Matrix.of fun i' j' => v (i.succAbove i') (x' j') := by
        ext i' j'
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.snoc_castSucc]
      rw [hsub]
      ring
    have hC := Fintype.linearIndependent_iff.mp hv C hsum (Fin.last m)
    simp only [C, Fin.succAbove_last, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero,
      false_and, false_or] at hC
    exact hx' hC

/-- If the span of a family of functions has dimension at most `k`, every matrix of values of
`k + 1` members of the family at `k + 1` points has determinant zero. -/
theorem det_eq_zero_of_finrank_span_le {ι : Type*} (g : ι → X → ℂ) {k : ℕ}
    [FiniteDimensional ℂ (Submodule.span ℂ (range g))]
    (hk : Module.finrank ℂ (Submodule.span ℂ (range g)) ≤ k)
    (z : Fin (k + 1) → ι) (x : Fin (k + 1) → X) :
    (Matrix.of fun i j => g (z i) (x j)).det = 0 := by
  classical
  let w : Fin (k + 1) → Submodule.span ℂ (range g) := fun i =>
    ⟨g (z i), Submodule.subset_span ⟨z i, rfl⟩⟩
  have hw : ¬ LinearIndependent ℂ w := fun hli => by
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hw
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, fun h0 => hi (congrFun h0 i), ?_⟩
  funext j
  have h := congrArg (fun u : Submodule.span ℂ (range g) => (u : X → ℂ) (x j)) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, w] at h
  simpa only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] using h

/-- If every matrix of values of `k + 1` members of a family of functions at `k + 1` points has
determinant zero, the span of the family is finite-dimensional of dimension at most `k`. -/
theorem finrank_span_le_of_forall_det_eq_zero {ι : Type*} (g : ι → X → ℂ) (k : ℕ)
    (h : ∀ (z : Fin (k + 1) → ι) (x : Fin (k + 1) → X),
      (Matrix.of fun i j => g (z i) (x j)).det = 0) :
    FiniteDimensional ℂ (Submodule.span ℂ (range g)) ∧
      Module.finrank ℂ (Submodule.span ℂ (range g)) ≤ k := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ (range g)
  have hemb : ∀ f : Fin (k + 1) → b, Function.Injective f → False := by
    intro f hf
    have hli : LinearIndependent ℂ (fun i => (f i : X → ℂ)) := hbli.comp f hf
    have hz : ∀ i, ∃ z, g z = f i := fun i => hbsub (f i).2
    choose z hz using hz
    obtain ⟨x, hx⟩ := exists_det_ne_zero_of_linearIndependent hli
    apply hx
    rw [← h z x]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hz]
  have hfin : b.Finite := by
    by_contra hinf
    have : Infinite b := (Set.not_finite.mp hinf).to_subtype
    let f : Fin (k + 1) ↪ b := Fin.valEmbedding.trans (Infinite.natEmbedding b)
    exact hemb f f.injective
  have : Fintype b := hfin.fintype
  have hcard : Fintype.card b ≤ k := by
    by_contra hlt
    push Not at hlt
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (k + 1)) ≤ Fintype.card b by simpa using hlt)
    exact hemb f f.injective
  rw [← hbspan]
  refine ⟨FiniteDimensional.span_of_finite ℂ hfin, ?_⟩
  exact (finrank_span_le_card b).trans (by rw [Set.toFinset_card]; exact hcard)

end LinearAlgebra

section Holomorphic

variable {n : ℕ} {ι X : Type*}

/-- **Finite rank propagates through holomorphic families.** Let `g s` be a family of functions on
`X`, depending holomorphically on `s` in a connected open set `B ⊆ ℂⁿ` at every argument. If the
span of `g s` is finite-dimensional for every `s` in the nonempty open set `B ∩ O`, it is
finite-dimensional for every `s ∈ B`. -/
theorem finiteDimensional_span_of_holomorphic_family (g : (Fin n → ℂ) → ι → X → ℂ)
    {B O : Set (Fin n → ℂ)} (hB : IsOpen B) (hBc : IsPreconnected B)
    (hhol : ∀ i x, DifferentiableOn ℂ (fun s => g s i x) B) (hO : IsOpen O)
    (hne : (B ∩ O).Nonempty)
    (hfin : ∀ s ∈ B ∩ O, FiniteDimensional ℂ (Submodule.span ℂ (range (g s))))
    {s₀ : Fin n → ℂ} (hs₀ : s₀ ∈ B) :
    FiniteDimensional ℂ (Submodule.span ℂ (range (g s₀))) := by
  classical
  let det (k : ℕ) (z : Fin (k + 1) → ι) (x : Fin (k + 1) → X) (s : Fin n → ℂ) : ℂ :=
    (Matrix.of fun i j => g s (z i) (x j)).det
  have hdet : ∀ k z x, DifferentiableOn ℂ (det k z x) B := by
    intro k z x
    simp only [det, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    refine DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul ?_
    have hprod : (fun s => ∏ i, g s (z (σ i)) (x i)) = ∏ i, fun s => g s (z (σ i)) (x i) := by
      ext s; simp [Finset.prod_apply]
    rw [hprod]
    exact Finset.prod_induction _ (fun f => DifferentiableOn ℂ f B) (fun a b ha hb => ha.mul hb)
      (differentiableOn_const (1 : ℂ)) fun i _ => hhol _ _
  let U := B ∩ O
  have hUo : IsOpen U := hB.inter hO
  have : Nonempty U := hne.to_subtype
  have : LocallyCompactSpace U := hUo.locallyCompactSpace
  let A : ℕ → Set U := fun k => {t | ∀ z x, det k z x t.val = 0}
  have hAc : ∀ k, IsClosed (A k) := by
    intro k
    simp only [A, ofPred_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun x => isClosed_eq ?_ continuous_const
    exact (hdet k z x).continuousOn.comp_continuous continuous_subtype_val fun t => t.2.1
  have hAU : ⋃ k, A k = univ := by
    refine eq_univ_of_forall fun t => mem_iUnion.mpr ?_
    have := hfin t.val t.2
    exact ⟨_, fun z x => det_eq_zero_of_finrank_span_le (g t.val) le_rfl z x⟩
  obtain ⟨k, t₁, ht₁⟩ := nonempty_interior_of_iUnion_of_closed hAc hAU
  have hk : ∀ z x, det k z x s₀ = 0 := by
    intro z x
    have hV : Subtype.val '' interior (A k) ∈ 𝓝 t₁.val :=
      (hUo.isOpenMap_subtype_val _ isOpen_interior).mem_nhds ⟨t₁, ht₁, rfl⟩
    have h0 : det k z x =ᶠ[𝓝 t₁.val] 0 := by
      filter_upwards [hV] with s hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact interior_subset ht z x
    exact Meromorphic.eqOn_zero_of_isPreconnected_of_eventuallyEq_zero (hdet k z x) hB hBc
      t₁.2.1 h0 hs₀
  exact (finrank_span_le_of_forall_det_eq_zero (g s₀) k hk).1

end Holomorphic

end Langlands.Analysis
