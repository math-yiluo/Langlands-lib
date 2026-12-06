import Langlands.LocalField.IntegralMatrixReduction
import Langlands.BaseChange.CyclicRotationVanishing
import Langlands.BaseChange.ParabolicSubalgebraIntersectionPermutation

/-! # Waldspurger's lemma V 8

Let `α` be a block shape of `m + 1`, `ε` an unramified character of `F^×` and `D` a distribution
on `GL_{m+1}(F)` with `D(f(g · g⁻¹)) = ε(det g) D(f)`. If `ε(ϖ)^{α_1 + ⋯ + α_i} ≠ 1` for some
`i`, then for every value `c = |ϖ|^a` the distribution `D` vanishes on the characteristic function
of the invertible elements `x` of the Lie parahoric order `Lie I_α` with `|det x| = c`. The proof
splits that function along the residues of `x` modulo `ϖ`, compares the sums for `α` and its
cyclic rotation `β` by the adjoint-orbit count of the parabolic subalgebras, and uses that
conjugation by `ζ^{α_1 + ⋯ + α_i}` carries `Lie I_α` onto `Lie I_β`. See the paired Markdown.
-/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.Distribution
open scoped Pointwise

namespace Langlands.BaseChange

universe u

namespace LieParahoricRotationVanishing

open ParabolicSubalgebraIntersectionPermutation

section Sums

/-- Sums of a class function over two subsets of a finite set agree when the two subsets meet
every class in the same number of elements. -/
theorem sum_eq_of_card_filter_eq {M : Type*} [Fintype M] (r : M → M → Prop) [DecidableRel r]
    (hrefl : ∀ x, r x x) (hsymm : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z) (Φ : M → ℂ) (hΦ : ∀ x y, r x y → Φ x = Φ y)
    (P Q : Finset M) (hPQ : ∀ x, (P.filter (r x)).card = (Q.filter (r x)).card) :
    ∑ y ∈ P, Φ y = ∑ y ∈ Q, Φ y := by
  classical
  let N : M → ℂ := fun x => ((Finset.univ.filter (r x)).card : ℂ)
  have hN : ∀ x y, r x y → N x = N y := by
    intro x y hxy
    simp only [N]
    congr 2
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => htrans _ _ _ (hsymm _ _ hxy) h, fun h => htrans _ _ _ hxy h⟩
  have hN0 : ∀ x, N x ≠ 0 := by
    intro x
    simp only [N, ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
    exact Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrefl x⟩)
  have key : ∀ S : Finset M, ∑ y ∈ S, Φ y =
      ∑ x, ((S.filter (r x)).card : ℂ) * (Φ x / N x) := by
    intro S
    have h1 : ∀ y ∈ S, Φ y = ∑ x, if r x y then Φ x / N x else 0 := by
      intro y _
      have h2 : ∀ x, (if r x y then Φ x / N x else 0) = if r y x then Φ y / N y else 0 := by
        intro x
        by_cases hxy : r x y
        · rw [if_pos hxy, if_pos (hsymm _ _ hxy), hΦ _ _ hxy, hN _ _ hxy]
        · rw [if_neg hxy, if_neg fun h => hxy (hsymm _ _ h)]
      simp only [h2]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      change Φ y = N y * (Φ y / N y)
      rw [mul_div_cancel₀ _ (hN0 y)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [key P, key Q]
  simp only [hPQ]

end Sums

variable {F : Type u} [Field F] [ValuativeRel F] {m : ℕ}

section Residues

theorem resF_mul {x y : F} (hx : valuation F x ≤ 1) (hy : valuation F y ≤ 1) :
    resF (x * y) = resF x * resF y := by
  have hxy : valuation F (x * y) ≤ 1 := by
    rw [map_mul]
    exact mul_le_one' hx hy
  rw [resF_of_le hxy, resF_of_le hx, resF_of_le hy, ← map_mul]
  rfl

theorem resF_sum {ι : Type*} (s : Finset ι) {x : ι → F} (hx : ∀ i ∈ s, valuation F (x i) ≤ 1) :
    resF (∑ i ∈ s, x i) = ∑ i ∈ s, resF (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [resF_zero]
  | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      have hs : valuation F (∑ i ∈ s, x i) ≤ 1 :=
        Valuation.map_sum_le _ fun i hi => hx i (Finset.mem_insert_of_mem hi)
      rw [resF_add (hx j (Finset.mem_insert_self j s)) hs,
        ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

theorem isIntegralMatrix_of_mem_Kint {k : GL (Fin (m + 1)) F} (hk : k ∈ Kint F m) :
    IntegralMatrixReduction.IsIntegralMatrix (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
  ((mem_Kint_iff k).mp hk).1

theorem resMat_of_mem_Kint {k : GL (Fin (m + 1)) F} (hk : k ∈ Kint F m) :
    IntegralMatrixReduction.reduce (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      ((red F m ⟨k, hk⟩ : GeneralLinear (m + 1) 𝓀[F]) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) := by
  funext p q
  exact (red_apply_resF ⟨k, hk⟩ p q).symm

/-- Membership in the Lie parahoric order through the residue matrix. -/
theorem inOrd_iff_resMat_mem (B : BlockShape (m + 1)) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    InOrd (blkOf B) x ↔ IntegralMatrixReduction.IsIntegralMatrix x ∧ IntegralMatrixReduction.reduce x ∈ parabolicSubalgebra 𝓀[F] B := by
  constructor
  · intro h
    refine ⟨fun p q => (h p q).1, fun {p q} hpq => ?_⟩
    exact (resF_eq_zero_iff (h p q).1).mpr ((h p q).2 hpq)
  · rintro ⟨hint, hres⟩ p q
    exact ⟨hint p q, fun hpq => (resF_eq_zero_iff (hint p q)).mp (hres hpq)⟩

end Residues

section Cells

/-- The elements `x` of `GL_{m+1}(F)` with integral entries, residue matrix `A` and
`|det x| = c`. -/
def cellSet (c : ValueGroupWithZero F) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) :
    Set (GL (Fin (m + 1)) F) :=
  {x | IntegralMatrixReduction.IsIntegralMatrix (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
    IntegralMatrixReduction.reduce (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = A ∧
      valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = c}

/-- Conjugating by an element `k` of `GL_{m+1}(𝔬)` moves the cell of `A` to the cell of the
conjugate of `A` by the reduction of `k`. -/
theorem conj_mem_cellSet_iff (c : ValueGroupWithZero F) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F])
    {k : GL (Fin (m + 1)) F} (hk : k ∈ Kint F m) (x : GL (Fin (m + 1)) F) :
    k * x * k⁻¹ ∈ cellSet c (conj (red F m ⟨k, hk⟩) A) ↔ x ∈ cellSet c A := by
  have hfwd : ∀ (k : GL (Fin (m + 1)) F) (hk : k ∈ Kint F m) (x : GL (Fin (m + 1)) F)
      (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]), x ∈ cellSet c A →
      k * x * k⁻¹ ∈ cellSet c (conj (red F m ⟨k, hk⟩) A) := by
    rintro k hk x A ⟨hint, hres, hdet⟩
    have hk' : k⁻¹ ∈ Kint F m := inv_mem hk
    have h1 := isIntegralMatrix_of_mem_Kint hk
    have h2 := isIntegralMatrix_of_mem_Kint hk'
    refine ⟨?_, ?_, ?_⟩
    · rw [Units.val_mul, Units.val_mul]
      exact IntegralMatrixReduction.IsIntegralMatrix.mul (IntegralMatrixReduction.IsIntegralMatrix.mul h1 hint) h2
    · rw [Units.val_mul, Units.val_mul, IntegralMatrixReduction.reduce_mul (IntegralMatrixReduction.IsIntegralMatrix.mul h1 hint) h2,
        IntegralMatrixReduction.reduce_mul h1 hint, hres, resMat_of_mem_Kint hk, resMat_of_mem_Kint hk']
      have : (⟨k⁻¹, hk'⟩ : Kint F m) = (⟨k, hk⟩ : Kint F m)⁻¹ := rfl
      rw [this, map_inv]
      rfl
    · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hdet,
        mul_comm _ c, mul_assoc, ← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one, map_one, mul_one]
  constructor
  · intro h
    have h' := hfwd k⁻¹ (inv_mem hk) _ _ h
    have hx : k⁻¹ * (k * x * k⁻¹) * k⁻¹⁻¹ = x := by group
    have hA : conj (red F m ⟨k⁻¹, inv_mem hk⟩) (conj (red F m ⟨k, hk⟩) A) = A := by
      have : (⟨k⁻¹, inv_mem hk⟩ : Kint F m) = (⟨k, hk⟩ : Kint F m)⁻¹ := rfl
      rw [this, map_inv, conj_inv_conj]
    rwa [hx, hA] at h'
  · exact hfwd k hk x A

theorem valuation_det_of_mem_principalLevel {k : GL (Fin (m + 1)) F}
    (hk : k ∈ Conductor.principalLevelSubgroup F m 1) :
    valuation F (k : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = 1 :=
  CyclicRotationVanishing.valuation_det_of_mem_Kint (principalLevel_one_le_Kint hk)

/-- Cells are stable under right multiplication by the principal congruence subgroup of level
one. -/
theorem mul_mem_cellSet {c : ValueGroupWithZero F} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]}
    {x k : GL (Fin (m + 1)) F} (hx : x ∈ cellSet c A)
    (hk : k ∈ Conductor.principalLevelSubgroup F m 1) : x * k ∈ cellSet c A := by
  obtain ⟨hint, hres, hdet⟩ := hx
  obtain ⟨hkK, hred⟩ := (mem_principalLevel_one_iff k).mp hk
  have h1 := isIntegralMatrix_of_mem_Kint hkK
  refine ⟨?_, ?_, ?_⟩
  · rw [Units.val_mul]
    exact IntegralMatrixReduction.IsIntegralMatrix.mul hint h1
  · rw [Units.val_mul, IntegralMatrixReduction.reduce_mul hint h1, resMat_of_mem_Kint hkK, hred, hres]
    exact Matrix.mul_one _
  · rw [Units.val_mul, Matrix.det_mul, map_mul, hdet, valuation_det_of_mem_principalLevel hk,
      mul_one]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A set stable under right multiplication by an open subgroup is clopen. -/
theorem isClopen_of_mul_mem {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : OpenSubgroup G) (S : Set G) (h : ∀ x ∈ S, ∀ k ∈ H, x * k ∈ S) : IsClopen S := by
  have hopen : ∀ T : Set G, (∀ x ∈ T, ∀ k ∈ H, x * k ∈ T) → IsOpen T := by
    intro T hT
    have hTH : T * (H : Set G) = T := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, k, hk, rfl⟩
        exact hT x hx k hk
      · intro x hx
        exact ⟨x, hx, 1, H.one_mem, mul_one x⟩
    rw [← hTH]
    exact H.isOpen.mul_left
  refine ⟨?_, hopen S h⟩
  rw [← isOpen_compl_iff]
  refine hopen _ fun x hx k hk hxk => hx ?_
  have := h _ hxk k⁻¹ (H.inv_mem hk)
  rwa [mul_inv_cancel_right] at this

theorem isClopen_cellSet (c : ValueGroupWithZero F) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) :
    IsClopen (cellSet c A) :=
  isClopen_of_mul_mem (Conductor.principalLevelOpenSubgroup F m 1) _
    fun _ hx _ hk => mul_mem_cellSet hx hk

open Classical in
/-- The characteristic function of a cell when the cell is compact, and `0` otherwise. -/
def cellFun (c : ValueGroupWithZero F) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) :
    SchwartzBruhat (GL (Fin (m + 1)) F) :=
  if h : IsCompact (cellSet c A) then
    Hecke.TestFunction.characteristic (isClopen_cellSet c A) h
  else 0

/-- Conjugating the cell function of `A` by `k⁻¹ ∈ GL_{m+1}(𝔬)` gives the cell function of the
conjugate of `A` by the reduction of `k`. -/
theorem pullback_cellFun (c : ValueGroupWithZero F)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) {k : GL (Fin (m + 1)) F} (hk : k ∈ Kint F m) :
    Hecke.TestFunction.pullback (conjugationHomeomorph k⁻¹) (cellFun c A) =
      cellFun c (conj (red F m ⟨k, hk⟩) A) := by
  classical
  have hpre : (conjugationHomeomorph k⁻¹) ⁻¹' cellSet c A =
      cellSet c (conj (red F m ⟨k, hk⟩) A) := by
    ext x
    change k⁻¹ * x * k⁻¹⁻¹ ∈ cellSet c A ↔ x ∈ cellSet c (conj (red F m ⟨k, hk⟩) A)
    rw [← conj_mem_cellSet_iff c A hk]
    have : k * (k⁻¹ * x * k⁻¹⁻¹) * k⁻¹ = x := by group
    rw [this]
  have hcpt : IsCompact (cellSet c (conj (red F m ⟨k, hk⟩) A)) ↔ IsCompact (cellSet c A) := by
    rw [← hpre, Homeomorph.isCompact_preimage]
  apply Subtype.ext
  funext x
  change cellFun c A (k⁻¹ * x * k⁻¹⁻¹) = cellFun c (conj (red F m ⟨k, hk⟩) A) x
  by_cases h : IsCompact (cellSet c A)
  · have h' := hcpt.mpr h
    simp only [cellFun, h, h', ↓reduceDIte, Hecke.TestFunction.characteristic_apply]
    have hx : k⁻¹ * x * k⁻¹⁻¹ ∈ cellSet c A ↔ x ∈ cellSet c (conj (red F m ⟨k, hk⟩) A) := by
      rw [← hpre]
      rfl
    by_cases hmem : x ∈ cellSet c (conj (red F m ⟨k, hk⟩) A)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hx.mpr hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h => hmem (hx.mp h))]
  · have h' : ¬ IsCompact (cellSet c (conj (red F m ⟨k, hk⟩) A)) := fun h' => h (hcpt.mp h')
    simp only [cellFun, h, h', ↓reduceDIte]
    rfl

open Classical in
/-- The characteristic function of `{x ∈ GL_{m+1}(F) : x ∈ Lie I_B, |det x| = c}` is the sum of
the cell functions over the parabolic subalgebra `𝔭(B, k)`. -/
theorem eq_sum_cellFun [Fintype 𝓀[F]] (c : ValueGroupWithZero F) (B : BlockShape (m + 1))
    (f : SchwartzBruhat (GL (Fin (m + 1)) F))
    (hf : ∀ x, f x = if InOrd (blkOf B) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
      valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = c then 1 else 0) :
    f = ∑ A ∈ Finset.univ.filter
      (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F] => A ∈ parabolicSubalgebra 𝓀[F] B),
      cellFun c A := by
  classical
  -- each cell indexed by the parabolic subalgebra is compact
  have hsub : ∀ A ∈ parabolicSubalgebra 𝓀[F] B, cellSet c A ⊆ Function.support f := by
    rintro A hA x ⟨hint, hres, hdet⟩
    rw [Function.mem_support, hf]
    have hin : InOrd (blkOf B) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
      (inOrd_iff_resMat_mem B _).mpr ⟨hint, hres ▸ hA⟩
    simp [hin, hdet]
  have hcpt : ∀ A ∈ parabolicSubalgebra 𝓀[F] B, IsCompact (cellSet c A) := fun A hA =>
    (Hecke.TestFunction.isCompact_support f).of_isClosed_subset
      (isClopen_cellSet c A).isClosed (hsub A hA)
  apply Subtype.ext
  funext x
  rw [Submodule.coe_sum, Finset.sum_apply]
  have hterm : ∀ A ∈ Finset.univ.filter
      (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F] => A ∈ parabolicSubalgebra 𝓀[F] B),
      (cellFun c A : GL (Fin (m + 1)) F → ℂ) x =
        if IntegralMatrixReduction.reduce (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = A then
          (if IntegralMatrixReduction.IsIntegralMatrix (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
            valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = c then 1 else 0)
        else 0 := by
    intro A hA
    have hA' := (Finset.mem_filter.mp hA).2
    simp only [cellFun, hcpt A hA', ↓reduceDIte]
    change (cellSet c A).indicator (fun _ => (1 : ℂ)) x = _
    by_cases hmem : x ∈ cellSet c A
    · rw [Set.indicator_of_mem hmem, if_pos hmem.2.1, if_pos ⟨hmem.1, hmem.2.2⟩]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hr : IntegralMatrixReduction.reduce (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = A
      · rw [if_pos hr, if_neg]
        exact fun h => hmem ⟨h.1, hr, h.2⟩
      · rw [if_neg hr]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, hf]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hint : IntegralMatrixReduction.IsIntegralMatrix (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
  · have hiff := inOrd_iff_resMat_mem B (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    by_cases hres : IntegralMatrixReduction.reduce (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∈ parabolicSubalgebra 𝓀[F] B
    · rw [if_pos hres]
      exact if_congr (and_congr_left' (hiff.trans (and_iff_right hint) |>.trans
        (iff_of_true hres hint))) rfl rfl
    · rw [if_neg hres, if_neg]
      exact fun h => hres (hiff.mp h.1).2
  · have h1 : ¬ InOrd (blkOf B) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := fun h =>
      hint ((inOrd_iff_resMat_mem B _).mp h).1
    rw [if_neg (fun h => h1 h.1)]
    simp [hint]

end Cells

section Rotation

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : 𝒪[F]} (hπ : Irreducible π)

/-- Conjugation by `ζ^{C.startN i}` carries the Lie parahoric order of `C` onto that of its
rotation by `i` blocks. -/
theorem inOrd_rotateShape_conj_iff (C : BlockShape (m + 1)) {i : ℕ} (hi : i ≤ C.length)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) :
    InOrd (blkOf (rotateShape C i))
        (((iwahoriRotation hπ m ^ C.startN i : GL (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F) * X *
          (((iwahoriRotation hπ m ^ C.startN i)⁻¹ : GL (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F)) ↔
      InOrd (blkOf C) X := by
  have hmv : ∀ g : GL (Fin (m + 1)) F, Matrix.mulVecLin (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      ((Matrix.GeneralLinearGroup.toLin g : (Module.End F (Fin (m + 1) → F))ˣ) :
        Module.End F (Fin (m + 1) → F)) := fun g => (Matrix.GeneralLinearGroup.coe_toLin g).symm
  rw [← mulVecLin_mem_order_compositionChain_iff hπ, ← mulVecLin_mem_order_compositionChain_iff hπ,
    Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hmv, hmv, map_inv, map_pow, toLin_iwahoriRotation,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
  set Z := rotationUnit hπ m ^ C.startN i with hZdef
  have hZ := rotationUnit_pow_mem_compositionChain_iff_of_jump hπ (C := C) (D := rotateShape C i)
    (C.startN_le i) rfl (compositionJump_rotateShape C hi (C.startN_le i))
  rw [← hZdef] at hZ
  have hZZ (w : Fin (m + 1) → F) :
      ((Z⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) : Module.End F (Fin (m + 1) → F))
        ((Z : Module.End F (Fin (m + 1) → F)) w) = w := by
    rw [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Module.End.one_apply]
  have hZZ' (w : Fin (m + 1) → F) :
      (Z : Module.End F (Fin (m + 1) → F))
        (((Z⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) : Module.End F (Fin (m + 1) → F)) w) = w := by
    rw [← Module.End.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Module.End.one_apply]
  set Y := Matrix.mulVecLin X
  rw [LatticeChain.mem_order, LatticeChain.mem_order]
  constructor
  · intro hX l v hv
    have h1 := hX _ _ ((hZ l v).mpr hv)
    rw [Module.End.mul_apply, Module.End.mul_apply, hZZ] at h1
    exact (hZ l (Y v)).mp h1
  · intro hX j w hw
    have h1 : ((Z⁻¹ : (Module.End F (Fin (m + 1) → F))ˣ) :
        Module.End F (Fin (m + 1) → F)) w ∈ (compositionChain hπ C).lattice (j - (i : ℤ)) := by
      apply (hZ (j - (i : ℤ)) _).mp
      rw [sub_add_cancel, hZZ']
      exact hw
    have h2 := (hZ (j - (i : ℤ)) _).mpr (hX _ _ h1)
    rw [sub_add_cancel] at h2
    rw [Module.End.mul_apply, Module.End.mul_apply]
    exact h2

end Rotation

end LieParahoricRotationVanishing

open LieParahoricRotationVanishing ParabolicSubalgebraIntersectionPermutation

open Classical in
/-- **Waldspurger's lemma V 8.** Let `α` be a block shape of `m + 1`, `ε` an unramified character
of `F^×`, and `D` a distribution on `GL_{m+1}(F)` with `D(f(g · g⁻¹)) = ε(det g) D(f)`. If
`ε(ϖ)^{α_1 + ⋯ + α_i} ≠ 1` for some `i`, then for every integer `a` the distribution `D` vanishes on
the characteristic function of the invertible matrices in the Lie parahoric order of `α` whose
determinant has the valuation of `ϖ^a`. -/
def LieParahoricRotationVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : 𝒪[F]) (hπ : Irreducible π) (m : ℕ) (α : BlockShape (m + 1)) (a : ℤ)
    (ε : Fˣ →* ℂˣ), (∀ u : Fˣ, valuation F (u : F) = 1 → ε u = 1) →
    (∃ i ≤ α.length, (ε (Units.mk0 (π : F) (coe_uniformizer_ne_zero hπ)) : ℂ) ^ α.startN i ≠ 1) →
    ∀ D : Distribution (GL (Fin (m + 1)) F),
      (∀ (g : GL (Fin (m + 1)) F) (f : SchwartzBruhat (GL (Fin (m + 1)) F)),
        D (Hecke.TestFunction.pullback (conjugationHomeomorph g) f) =
          (ε (Matrix.GeneralLinearGroup.det g) : ℂ) * D f) →
    ∀ f : SchwartzBruhat (GL (Fin (m + 1)) F),
      (∀ x, f x = if InOrd (blkOf α) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
          valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = valuation F (π : F) ^ a
        then 1 else 0) →
      D f = 0

theorem lieParahoricRotationVanishing : LieParahoricRotationVanishingStatement.{u} := by
  intro F _ _ _ _ π hπ m α a ε hε hεπ D hD f hf
  classical
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  obtain ⟨i, hi, hεi⟩ := hεπ
  set c := valuation F (π : F) ^ a with hc
  set z := iwahoriRotation hπ m with hz
  set β := rotateShape α i
  let Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F] → ℂ := fun A => D (cellFun c A)
  -- `Φ` is invariant under conjugation by `GL_{m+1}(k)`
  have hΦ : ∀ (g : GeneralLinear (m + 1) 𝓀[F]) A, Φ (conj g A) = Φ A := by
    intro g A
    obtain ⟨k, rfl⟩ := IntegralReduction.reduction_surjective (ValuativeRel.valuation F).integer m g
    have hdet : ε (Matrix.GeneralLinearGroup.det ((k : GL (Fin (m + 1)) F)⁻¹)) = 1 :=
      hε _ (CyclicRotationVanishing.valuation_det_of_mem_Kint (inv_mem k.2))
    have h := hD ((k : GL (Fin (m + 1)) F)⁻¹) (cellFun c A)
    rw [pullback_cellFun c A k.2, hdet, Units.val_one, one_mul] at h
    exact h
  -- the sums over `𝔭(α, k)` and `𝔭(β, k)` agree
  have hsum : ∀ (B : BlockShape (m + 1)) (fB : SchwartzBruhat (GL (Fin (m + 1)) F)),
      (∀ x, fB x = if InOrd (blkOf B) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
        valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = c then 1 else 0) →
      D fB = ∑ A ∈ Finset.univ.filter
        (fun A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F] => A ∈ parabolicSubalgebra 𝓀[F] B),
        Φ A := by
    intro B fB hfB
    rw [eq_sum_cellFun c B fB hfB, map_sum]
  let fβ := Hecke.TestFunction.pullback (conjugationHomeomorph (z ^ α.startN i)⁻¹) f
  have hfβ : ∀ x, fβ x = if InOrd (blkOf β) (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) ∧
      valuation F (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = c then 1 else 0 := by
    intro x
    change f ((z ^ α.startN i)⁻¹ * x * (z ^ α.startN i)⁻¹⁻¹) = _
    rw [hf]
    have hconj := inOrd_rotateShape_conj_iff hπ α hi
      (((z ^ α.startN i)⁻¹ * x * (z ^ α.startN i)⁻¹⁻¹ : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    have hx : ((z ^ α.startN i : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        (((z ^ α.startN i)⁻¹ * x * (z ^ α.startN i)⁻¹⁻¹ : GL (Fin (m + 1)) F) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        (((z ^ α.startN i)⁻¹ : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
        (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      group
    rw [← hz, hx] at hconj
    have hdet : (((z ^ α.startN i)⁻¹ * x * (z ^ α.startN i)⁻¹⁻¹ : GL (Fin (m + 1)) F) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = (x : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det := by
      rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
        ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
    rw [hdet]
    exact if_congr (and_congr_left' hconj.symm) rfl rfl
  have hαβ : D f = D fβ := by
    rw [hsum α f hf, hsum β fβ hfβ]
    refine sum_eq_of_card_filter_eq (fun X Y => ∃ g : GeneralLinear (m + 1) 𝓀[F], conj g X = Y)
      (fun X => ⟨1, ParabolicSubalgebraIntersectionPermutation.conj_one X⟩)
      (fun X Y ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ParabolicSubalgebraIntersectionPermutation.conj_inv_conj]⟩)
      (fun X Y Z ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h * g, by rw [ParabolicSubalgebraIntersectionPermutation.conj_mul, hg, hh]⟩) Φ
      (fun X Y ⟨g, hg⟩ => by rw [← hg, hΦ]) _ _ fun X => ?_
    have hP := parabolicSubalgebraIntersectionPermutation 𝓀[F] (m + 1) α β
      (rotateShape_size_perm α i).symm X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype] at hP
    simp only [Finset.filter_filter]
    exact hP
  -- conclude
  have h1 : D f = (ε (Matrix.GeneralLinearGroup.det (z ^ α.startN i)⁻¹) : ℂ) * D f := by
    exact hαβ.trans (hD _ f)
  have hu : (ε (Matrix.GeneralLinearGroup.det (z ^ α.startN i)⁻¹) : ℂ) ≠ 1 := by
    rw [map_inv, map_pow, map_inv, map_pow, hz,
      CyclicRotationVanishing.character_det_iwahoriRotation hπ ε hε,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact fun h => hεi (inv_eq_one.mp h)
  have h3 : (1 - (ε (Matrix.GeneralLinearGroup.det (z ^ α.startN i)⁻¹) : ℂ)) * D f = 0 := by
    rw [sub_mul, one_mul, ← h1, sub_self]
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hu
  · exact h

end Langlands.BaseChange
