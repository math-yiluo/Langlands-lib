import Langlands.Geometry.Building.DepthZero.GeneralLinear.PointParahoric

/-!
# Counting the affine roots of `GL_N` by their values at a point

Let `A` be apartment data of the diagonal torus of `GL_N` over a nonarchimedean local field and
`c_{kl}(x)` the root values at a point `x`. The affine roots are the functions
`y ↦ c_{kl}(y) + m` with `k ≠ l` and `m ∈ ℤ` (`GeneralLinearParahoric.affineRoot_apply_eq`,
`GeneralLinearParahoric.exists_affineRoot_eq`). Distinct triples `(k, l, m)` give distinct affine
roots. Translating by a vector with coordinates `z` changes `c_{kl}` by `z_k - z_l`, so the
derivative determines `(k, l)` and the constant shift determines `m`.

* `card_affineRoots_Ico` counts the affine roots with `r ≤ ψ(x) < s` for all real `r, s`.
  The count is `∑_{k ≠ l} (⌈s - c_{kl}(x)⌉ - ⌈r - c_{kl}(x)⌉).toNat`.
* `rootValue_isInt_of_isSpecialPoint` shows that at a special point every `c_{kl}(x)` with `k ≠ l`
  is an integer. The hyperplane of `c_{kl} + 0` is parallel to the hyperplane of an affine root
  vanishing at `x`, whose derivative is then `±(e_k − e_l)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.GeneralLinearPositiveDepth

open GeneralLinearParahoric

variable {F : Type u} [Field F] {N : ℕ}

/-- If `z_k - z_l = z_{k'} - z_{l'}` for every `z`, with `k ≠ l`, then `(k, l) = (k', l')`. -/
theorem eq_of_forall_sub_eq {k l k' l' : Fin N} (hkl : k ≠ l)
    (h : ∀ z : Fin N → ℝ, z k - z l = z k' - z l') : k = k' ∧ l = l' := by
  have hk : k' = k := by
    by_contra hk
    have h1 := h fun i => if i = k then (1 : ℝ) else 0
    by_cases hl' : l' = k
    · simp [hk, hkl.symm, hl'] at h1
      norm_num at h1
    · simp [hk, hkl.symm, hl'] at h1
  have hl : l' = l := by
    by_contra hl
    have h2 := h fun i => if i = l then (1 : ℝ) else 0
    simp [hl, hkl, hk] at h2
  exact ⟨hk.symm, hl.symm⟩

/-- If `z_k - z_l` and `z_{k'} - z_{l'}` vanish for the same `z`, with `k' ≠ l'`, then
`(k', l')` is `(k, l)` or `(l, k)`. -/
theorem eq_or_eq_swap_of_forall_sub_eq_zero_iff {k l k' l' : Fin N}
    (hkl' : k' ≠ l') (h : ∀ z : Fin N → ℝ, z k - z l = 0 ↔ z k' - z l' = 0) :
    (k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k) := by
  have hA : k = k' ∨ l = k' := by
    by_contra hA
    push Not at hA
    have hL : (fun i => if i = k' then (1 : ℝ) else 0) k -
        (fun i => if i = k' then (1 : ℝ) else 0) l = 0 := by
      simp [hA.1, hA.2]
    have hR := (h fun i => if i = k' then (1 : ℝ) else 0).1 hL
    simp [hkl'.symm] at hR
  have hB : k = l' ∨ l = l' := by
    by_contra hB
    push Not at hB
    have hL : (fun i => if i = l' then (1 : ℝ) else 0) k -
        (fun i => if i = l' then (1 : ℝ) else 0) l = 0 := by
      simp [hB.1, hB.2]
    have hR := (h fun i => if i = l' then (1 : ℝ) else 0).1 hL
    simp [hkl'] at hR
  rcases hA with hA | hA
  · exact Or.inl ⟨hA.symm, (hB.resolve_left fun e => hkl' (hA.symm.trans e)).symm⟩
  · exact Or.inr ⟨hA.symm, (hB.resolve_right fun e => hkl' (hA.symm.trans e)).symm⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (A : KPApartmentData (diagTorus F N) (localFieldOrder F))

/-- The derivative of `y ↦ c_{kl}(y) + m` on the vector with coordinates `z` is `z_k - z_l`. -/
theorem apply_vadd_of_apply_eq {k l : Fin N} {ψ : A.Apartment →ᵃ[ℝ] ℝ} {m : ℝ}
    (hψ : ∀ y, ψ y = rootValue A y k l + m) (x : A.Apartment) (w : V (diagonalSplitTorus F N)) :
    ψ ((Submodule.Quotient.mk w : TranslationSpace (diagTorus F N)) +ᵥ x) =
      ψ x + (eval _ (coordCharacter (F := F) k) w - eval _ (coordCharacter (F := F) l) w) := by
  rw [hψ, hψ, rootValue_mk_vadd]
  ring

/-- Affine roots of the form `c_{kl} + m` determine `(k, l, m)`. -/
theorem eq_of_apply_eq_apply {k l k' l' : Fin N} (hkl : k ≠ l) {m m' : ℝ}
    {ψ : A.Apartment →ᵃ[ℝ] ℝ} (hψ : ∀ y, ψ y = rootValue A y k l + m)
    (hψ' : ∀ y, ψ y = rootValue A y k' l' + m') (x : A.Apartment) :
    k = k' ∧ l = l' ∧ m = m' := by
  have hz : ∀ z : Fin N → ℝ, z k - z l = z k' - z l' := by
    intro z
    obtain ⟨w, hw⟩ := exists_eval_coordCharacter (F := F) z
    have h1 := apply_vadd_of_apply_eq A hψ x w
    have h2 := apply_vadd_of_apply_eq A hψ' x w
    rw [hw, hw] at h1
    rw [hw, hw] at h2
    linarith
  obtain ⟨rfl, rfl⟩ := eq_of_forall_sub_eq hkl hz
  refine ⟨rfl, rfl, ?_⟩
  have h1 := hψ x
  have h2 := hψ' x
  linarith

/-- The chosen affine root `y ↦ c_{kl}(y) + m` (and `0` when `k = l`). -/
def rootFunction (k l : Fin N) (m : ℤ) : A.Apartment →ᵃ[ℝ] ℝ :=
  if h : k ≠ l then (exists_affineRoot_eq A h m).choose else 0

theorem rootFunction_mem {k l : Fin N} (hkl : k ≠ l) (m : ℤ) :
    rootFunction A k l m ∈ A.affineRoots := by
  rw [rootFunction, dite_eq_left_of_eq_true (eq_true hkl)]
  exact (exists_affineRoot_eq A hkl m).choose_spec.1

theorem rootFunction_apply {k l : Fin N} (hkl : k ≠ l) (m : ℤ) (y : A.Apartment) :
    rootFunction A k l m y = rootValue A y k l + m := by
  rw [rootFunction, dite_eq_left_of_eq_true (eq_true hkl)]
  exact (exists_affineRoot_eq A hkl m).choose_spec.2 y

/-- For real `r, s`, the number of affine roots with `r ≤ ψ(x) < s` is
`∑_{k ≠ l} (⌈s - c_{kl}(x)⌉ - ⌈r - c_{kl}(x)⌉).toNat`.
When `r ≤ s`, each ceiling difference is nonnegative. -/
theorem card_affineRoots_Ico (x : A.Apartment) (r s : ℝ) :
    {ψ | ψ ∈ A.affineRoots ∧ r ≤ ψ x ∧ ψ x < s}.ncard =
      ∑ k, ∑ l, if k = l then 0 else
        (⌈s - rootValue A x k l⌉ - ⌈r - rootValue A x k l⌉).toNat := by
  classical
  let T : Finset (Σ _ : Fin N × Fin N, ℤ) := Finset.univ.sigma fun p =>
    if p.1 = p.2 then ∅ else Finset.Ico ⌈r - rootValue A x p.1 p.2⌉ ⌈s - rootValue A x p.1 p.2⌉
  let Φ : (Σ _ : Fin N × Fin N, ℤ) → (A.Apartment →ᵃ[ℝ] ℝ) := fun q =>
    rootFunction A q.1.1 q.1.2 q.2
  have hmemT : ∀ q : Σ _ : Fin N × Fin N, ℤ, q ∈ T ↔ q.1.1 ≠ q.1.2 ∧
      ⌈r - rootValue A x q.1.1 q.1.2⌉ ≤ q.2 ∧ q.2 < ⌈s - rootValue A x q.1.1 q.1.2⌉ := by
    rintro ⟨⟨k, l⟩, m⟩
    simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and]
    split_ifs with h
    · simp [h]
    · simp [h, Finset.mem_Ico]
  have hset : {ψ | ψ ∈ A.affineRoots ∧ r ≤ ψ x ∧ ψ x < s} = ↑(T.image Φ) := by
    ext ψ
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hψ, hr, hs⟩
      obtain ⟨k, l, hkl, m, hm⟩ := affineRoot_apply_eq A hψ
      refine ⟨⟨(k, l), m⟩, (hmemT _).2 ⟨hkl, ?_, ?_⟩, ?_⟩
      · rw [Int.ceil_le]
        have := hm x
        linarith
      · rw [Int.lt_ceil]
        have := hm x
        linarith
      · ext y
        simp only [Φ, rootFunction_apply A hkl, hm]
    · rintro ⟨⟨⟨k, l⟩, m⟩, hq, rfl⟩
      obtain ⟨hkl, h1, h2⟩ := (hmemT _).1 hq
      refine ⟨rootFunction_mem A hkl m, ?_, ?_⟩
      · rw [Int.ceil_le] at h1
        simp only [Φ, rootFunction_apply A hkl]
        linarith
      · rw [Int.lt_ceil] at h2
        simp only [Φ, rootFunction_apply A hkl]
        linarith
  have hinj : Set.InjOn Φ T := by
    rintro ⟨⟨k, l⟩, m⟩ hq ⟨⟨k', l'⟩, m'⟩ hq' heq
    obtain ⟨hkl, -⟩ := (hmemT _).1 hq
    obtain ⟨hkl', -⟩ := (hmemT _).1 hq'
    have h1 : ∀ y, Φ ⟨(k, l), m⟩ y = rootValue A y k l + m := rootFunction_apply A hkl m
    have h2 : ∀ y, Φ ⟨(k, l), m⟩ y = rootValue A y k' l' + m' := by
      intro y
      rw [heq]
      exact rootFunction_apply A hkl' m' y
    obtain ⟨rfl, rfl, hm⟩ := eq_of_apply_eq_apply A hkl h1 h2 x
    have : m = m' := by exact_mod_cast hm
    subst this
    rfl
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_sigma,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rfl
  · rw [Int.card_Ico]

/-- **Special points.** At a special point of the apartment every root value `c_{kl}(x)` is an
integer. -/
theorem rootValue_isInt_of_isSpecialPoint (x : A.Apartment)
    (hx : AffineRootSystem.IsSpecialPoint A.affineRoots x) {k l : Fin N} (hkl : k ≠ l) :
    ∃ n : ℤ, rootValue A x k l = n := by
  have hlinv : ∀ {k l : Fin N} {ψ : A.Apartment →ᵃ[ℝ] ℝ} {m : ℝ},
      (∀ y, ψ y = rootValue A y k l + m) → ∀ (z : Fin N → ℝ) (w : V (diagonalSplitTorus F N)),
        (∀ i, eval _ (coordCharacter (F := F) i) w = z i) →
          ψ.linear (Submodule.Quotient.mk w) = z k - z l := by
    intro k l ψ m hψ z w hw
    have h1 := apply_vadd_of_apply_eq A hψ x w
    have h2 := ψ.map_vadd x (Submodule.Quotient.mk w)
    rw [vadd_eq_add] at h2
    rw [hw, hw] at h1
    linarith
  have hlin : ∀ ψ ∈ A.affineRoots, ψ.linear ≠ 0 := by
    intro ψ hψ h0
    obtain ⟨k, l, hkl, m, hm⟩ := affineRoot_apply_eq A hψ
    obtain ⟨w, hw⟩ := exists_eval_coordCharacter (F := F) fun i => if i = k then 1 else 0
    have h1 := hlinv hm _ w hw
    rw [h0, LinearMap.zero_apply] at h1
    simp [hkl.symm] at h1
  rw [AffineRootSystem.isSpecialPoint_iff_ker hlin] at hx
  obtain ⟨ψ', hψ'v, hker⟩ := hx (rootFunction A k l 0) (rootFunction_mem A hkl 0)
  obtain ⟨hψ', hψ'x⟩ := AffineRootSystem.mem_vanishingRoots.1 hψ'v
  obtain ⟨k', l', hkl', m', hm'⟩ := affineRoot_apply_eq A hψ'
  have hz : ∀ z : Fin N → ℝ, z k - z l = 0 ↔ z k' - z l' = 0 := by
    intro z
    obtain ⟨w, hw⟩ := exists_eval_coordCharacter (F := F) z
    have e1 := hlinv (rootFunction_apply A hkl 0) z w hw
    have e2 := hlinv hm' z w hw
    have h := congrArg (fun K => Submodule.Quotient.mk w ∈ K) hker
    simp only [LinearMap.mem_ker, e1, e2] at h
    exact Iff.of_eq h
  rcases eq_or_eq_swap_of_forall_sub_eq_zero_iff hkl' hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨-m', ?_⟩
    have := hm' x
    push_cast
    linarith
  · refine ⟨m', ?_⟩
    have := hm' x
    rw [rootValue_swap] at this
    linarith

end Langlands.Geometry.Building.GeneralLinearPositiveDepth
