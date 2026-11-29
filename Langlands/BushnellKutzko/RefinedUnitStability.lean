import Langlands.BushnellKutzko.LatticeChainGradedMatrices
import Langlands.BushnellKutzko.UnitFiltrationQuotient
import Langlands.BushnellKutzko.SimpleStratumPairGroups

/-! # Conjugation-stable subgroups containing the units of a coarser chain -/

noncomputable section

open ValuativeRel IsLocalRing Matrix

namespace Langlands.BushnellKutzko.LatticeChain

universe uK uV

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type uV} [AddCommGroup V] [Module K V]

local notation "A" => Module.End K V
local notation "G" => (Module.End K V)ˣ

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A basis splitting a chain splits every chain whose lattices are among its lattices. -/
theorem splits_of_refinement {M L : LatticeChain 𝒪[K] K V}
    (href : ∀ i, ∃ j, L.lattice j = M.lattice i) {κ : Type*} [Fintype κ] {w : κ → V}
    (hw : L.Splits w) : M.Splits w := by
  intro c i hc k
  obtain ⟨j, hj⟩ := href i
  rw [← hj] at hc ⊢
  exact hw c j hc k

/-- The diagonal unit of a basis multiplying the `j`th vector by the uniformizer. -/
def uniformizerDiagonalUnit {d : ℕ} {π : 𝒪[K]} (hπ : Irreducible π)
    (b : Module.Basis (Fin d) K V) (j : Fin d) : G where
  val := (LinearMap.toMatrixAlgEquiv b).symm
    (Matrix.diagonal (Function.update (1 : Fin d → K) j (π : K)))
  inv := (LinearMap.toMatrixAlgEquiv b).symm
    (Matrix.diagonal (Function.update (1 : Fin d → K) j (π : K)⁻¹))
  val_inv := by
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have : (fun k => Function.update (1 : Fin d → K) j (π : K) k *
        Function.update (1 : Fin d → K) j (π : K)⁻¹ k) = 1 := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp [mul_inv_cancel₀ (coe_uniformizer_ne_zero hπ)]
      · simp [Function.update_of_ne hk]
    rw [this, Pi.one_def, Matrix.diagonal_one, map_one]
  inv_val := by
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have : (fun k => Function.update (1 : Fin d → K) j (π : K)⁻¹ k *
        Function.update (1 : Fin d → K) j (π : K) k) = 1 := by
      funext k
      by_cases hk : k = j
      · subst hk
        simp [inv_mul_cancel₀ (coe_uniformizer_ne_zero hπ)]
      · simp [Function.update_of_ne hk]
    rw [this, Pi.one_def, Matrix.diagonal_one, map_one]

section Matrices

variable (L : LatticeChain 𝒪[K] K V) {d : ℕ} (b : Module.Basis (Fin d) K V)

/-- The `(i, j)` entry of a filtered endomorphism, as an endomorphism, has the same depth. -/
theorem single_mem_endFiltration (hb : L.Splits b) {n : ℤ} {x : A}
    (hx : x ∈ L.endFiltration n) (i j : Fin d) :
    (LinearMap.toMatrixAlgEquiv b).symm (single i j (LinearMap.toMatrix b b x i j)) ∈
      L.endFiltration n := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [L.mem_endFiltration_iff_matrix_ord hπ b hb] at hx ⊢
  intro k l hkl
  have hm : LinearMap.toMatrix b b ((LinearMap.toMatrixAlgEquiv b).symm
      (single i j (LinearMap.toMatrix b b x i j))) = single i j (LinearMap.toMatrix b b x i j) :=
    (LinearMap.toMatrixAlgEquiv b).apply_symm_apply _
  rw [hm] at hkl ⊢
  by_cases hij : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := hij
    rw [single_apply_same] at hkl ⊢
    exact hx i j hkl
  · exact absurd (single_apply_of_ne _ _ _ _ _ hij) hkl

/-- A diagonal entry of positive depth for a chain lies in the radical of every chain whose
lattices are among the lattices of the first and which the basis also splits. -/
theorem single_diag_mem_endFiltration_one {M : LatticeChain 𝒪[K] K V} (hb : L.Splits b)
    (hbM : M.Splits b) {n : ℤ} (hn : 1 ≤ n) {T : A} (i : Fin d) (c : K)
    (hT : LinearMap.toMatrix b b T = single i i c) (hTL : T ∈ L.endFiltration n) :
    T ∈ M.endFiltration 1 := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [L.mem_endFiltration_iff_matrix_ord hπ b hb, hT] at hTL
  rw [M.mem_endFiltration_iff_matrix_ord hπ b hbM, hT]
  intro k l hkl
  by_cases hij : i = k ∧ i = l
  · obtain ⟨hik, hil⟩ := hij
    subst hik
    subst hil
    have h := hTL i i hkl
    rw [single_apply_same] at hkl h ⊢
    dsimp only at h ⊢
    have heL : (0 : ℤ) < L.period := by exact_mod_cast L.period_pos
    have heM : (1 : ℤ) ≤ M.period := by exact_mod_cast M.period_pos
    have hord : 1 ≤ ordOf hπ c := by
      by_contra! hlt
      have : (L.period : ℤ) * ordOf hπ c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos heL.le (by omega)
      have hn' : (1 : ℤ) ≤ n := hn
      linarith
    have : (1 : ℤ) ≤ M.period * ordOf hπ c := by nlinarith
    linarith
  · exact absurd (single_apply_of_ne _ _ _ _ _ hij) hkl

/-- Conjugating an off-diagonal entry by the uniformizer at its column multiplies it by the
uniformizer, which raises its depth by the period. -/
theorem conj_single_mem_endFiltration {π : 𝒪[K]} (hπ : Irreducible π) (hb : L.Splits b) {n : ℤ} {T : A} {i j : Fin d}
    (hij : i ≠ j) (c : K) (hT : LinearMap.toMatrix b b T = single i j c)
    (hTL : T ∈ L.endFiltration n) :
    (((uniformizerDiagonalUnit hπ b j)⁻¹ : G) : A) * T * (uniformizerDiagonalUnit hπ b j : A) ∈
      L.endFiltration (n + 1) := by
  classical
  rw [L.mem_endFiltration_iff_matrix_ord hπ b hb, hT] at hTL
  rw [L.mem_endFiltration_iff_matrix_ord hπ b hb]
  have hm : LinearMap.toMatrix b b ((((uniformizerDiagonalUnit hπ b j)⁻¹ : G) : A) * T *
      (uniformizerDiagonalUnit hπ b j : A)) =
      Matrix.diagonal (Function.update (1 : Fin d → K) j (π : K)⁻¹) * single i j c *
        Matrix.diagonal (Function.update (1 : Fin d → K) j (π : K)) := by
    change LinearMap.toMatrixAlgEquiv b ((LinearMap.toMatrixAlgEquiv b).symm
      (Matrix.diagonal (Function.update (1 : Fin d → K) j (π : K)⁻¹)) * T *
        (LinearMap.toMatrixAlgEquiv b).symm
          (Matrix.diagonal (Function.update (1 : Fin d → K) j (π : K)))) = _
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    congr 2
  rw [hm]
  intro k l hkl
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hkl ⊢
  by_cases hkl' : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := hkl'
    rw [single_apply_same, Function.update_of_ne hij, Function.update_self, Pi.one_apply,
      one_mul] at hkl ⊢
    have hc : c ≠ 0 := left_ne_zero_of_mul hkl
    have h := hTL i j (by rwa [single_apply_same])
    rw [single_apply_same] at h
    rw [ordOf_mul hπ hc (coe_uniformizer_ne_zero hπ)]
    have h1 : ordOf hπ (π : K) = 1 := by
      simpa using ordOf_zpow hπ (1 : ℤ)
    rw [h1]
    have he : (1 : ℤ) ≤ L.period := by exact_mod_cast L.period_pos
    dsimp only at h ⊢
    rw [mul_add, mul_one]
    linarith
  · rw [single_apply_of_ne _ _ _ _ _ hkl', mul_zero, zero_mul] at hkl
    exact absurd rfl hkl

end Matrices

/-- **Stability of refined units.** Let every lattice of `M` be a lattice of `L`. A subgroup of
`Aut_K(V)` containing `U¹(M)` contains `U¹(L)` provided it is stable under conjugation within
`U¹(L)`: whenever `x` and `y⁻¹ x y` lie in `U¹(L)` and `y⁻¹ x y` lies in the subgroup, so does
`x`.

The proof descends through `U^k(L)`. Modulo `U^{k+1}(L)`, an element of `U^k(L)` is the sum of
its matrix entries in a basis splitting both chains. Diagonal entries lie in the radical of `M`,
and conjugation by a diagonal unit with one uniformizer entry pushes an off-diagonal entry into
`U^{k+1}(L)`. -/
theorem unitFiltration_one_le_of_conj_stable {M L : LatticeChain 𝒪[K] K V}
    (href : ∀ i, ∃ j, L.lattice j = M.lattice i) (N : Subgroup G)
    (hM : M.unitFiltration 1 ≤ N)
    (hstab : ∀ y x : G, x ∈ L.unitFiltration 1 → y⁻¹ * x * y ∈ L.unitFiltration 1 →
      y⁻¹ * x * y ∈ N → x ∈ N) :
    L.unitFiltration 1 ≤ N := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨d, b, hb⟩ := L.exists_basis_splits hπ
  have hbM : M.Splits b := splits_of_refinement href hb
  obtain ⟨m, hm, hmle⟩ := LatticeChain.exists_unitFiltration_le M L (le_refl 1)
  -- the descending step
  have step : ∀ k : ℕ, 1 ≤ k → L.unitFiltration (k + 1) ≤ N → L.unitFiltration k ≤ N := by
    intro k hk hN x hx
    have hkk : k + 1 ≤ k + k := by omega
    let a : A := (x : A) - 1
    have ha : a ∈ L.endFiltration k := hx.2.2
    let T (i j : Fin d) : A :=
      (LinearMap.toMatrixAlgEquiv b).symm (single i j (LinearMap.toMatrix b b a i j))
    have hT (i j : Fin d) : T i j ∈ L.endFiltration k :=
      L.single_mem_endFiltration b hb ha i j
    have hTm (i j : Fin d) : LinearMap.toMatrix b b (T i j) =
        single i j (LinearMap.toMatrix b b a i j) :=
      (LinearMap.toMatrixAlgEquiv b).apply_symm_apply _
    have hf (i j : Fin d) := L.exists_mem_unitFiltration hk (hT i j)
    choose f hfU hfv using hf
    have hfN (i j : Fin d) : f i j ∈ N := by
      by_cases hij : i = j
      · subst hij
        have hTM := L.single_diag_mem_endFiltration_one b hb hbM (n := k)
          (by exact_mod_cast hk) i _ (hTm i i) (hT i i)
        obtain ⟨g, hg, hgv⟩ := M.exists_mem_unitFiltration (le_refl 1) hTM
        have : f i i = g := Units.ext (by rw [hfv, hgv])
        rw [this]
        exact hM hg
      · let y := uniformizerDiagonalUnit hπ b j
        have hc := L.conj_single_mem_endFiltration b hπ hb hij _ (hTm i j) (hT i j)
        obtain ⟨g, hg, hgv⟩ := L.exists_mem_unitFiltration (n := k + 1) (by omega)
          (by exact_mod_cast hc)
        have hconj : y⁻¹ * f i j * y = g := by
          apply Units.ext
          rw [hgv, Units.val_mul, Units.val_mul, hfv, mul_add, add_mul, mul_one,
            Units.inv_mul]
        refine hstab y (f i j) (L.unitFiltration_antitone hk (hfU i j)) ?_ ?_
        · rw [hconj]
          exact L.unitFiltration_antitone (by omega) hg
        · rw [hconj]
          exact hN hg
    have hsumT : a = ∑ i, ∑ j, T i j := by
      apply (LinearMap.toMatrixAlgEquiv b).injective
      simp only [map_sum, T, AlgEquiv.apply_symm_apply]
      exact matrix_eq_sum_single (LinearMap.toMatrix b b a)
    -- the image of `N ∩ U^k(L)` in the additive quotient contains the class of `x`
    have hsum : L.unitFiltrationToQuotient hkk ⟨x, hx⟩ =
        ∏ i, ∏ j, L.unitFiltrationToQuotient hkk ⟨f i j, hfU i j⟩ := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_prod, LatticeChain.unitFiltrationToQuotient_apply,
        ← Submodule.mkQ_apply, ← map_sum]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_sum, hfv, add_sub_cancel_left]
      exact hsumT
    have hmem : L.unitFiltrationToQuotient hkk ⟨x, hx⟩ ∈
        (N.subgroupOf (L.unitFiltration k)).map (L.unitFiltrationToQuotient hkk) := by
      rw [hsum]
      refine Subgroup.prod_mem _ fun i _ => Subgroup.prod_mem _ fun j _ => ?_
      exact ⟨⟨f i j, hfU i j⟩, hfN i j, rfl⟩
    obtain ⟨n, hn, hφn⟩ := hmem
    have hker : n⁻¹ * ⟨x, hx⟩ ∈ (L.unitFiltrationToQuotient hkk).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hφn, inv_mul_cancel]
    rw [L.mem_ker_unitFiltrationToQuotient] at hker
    have h1 := hN hker
    have h2 : (n : G) ∈ N := hn
    have : x = (n : G) * ((n⁻¹ * ⟨x, hx⟩ : L.unitFiltration k) : G) := by
      simp
    rw [this]
    exact mul_mem h2 h1
  have hdesc : ∀ t : ℕ, t ≤ m - 1 → L.unitFiltration (m - t) ≤ N := by
    intro t
    induction t with
    | zero => intro _; simpa using hmle.trans hM
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      have hk : m - (t + 1) + 1 = m - t := by omega
      exact step (m - (t + 1)) (by omega) (by rw [hk]; exact h)
  have := hdesc (m - 1) le_rfl
  rwa [show m - (m - 1) = 1 by omega] at this

end Langlands.BushnellKutzko.LatticeChain
