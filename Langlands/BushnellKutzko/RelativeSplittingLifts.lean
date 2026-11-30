import Langlands.BushnellKutzko.RelativeSplittingBlocks

/-! # Lifts of layer bases as splitting bases

Let `𝓛` be a lattice chain normalized by `E`, of period `e` over the integers of `E`, and
`b i` bases of its layers `L_i / L_{i+1}`, `0 ≤ i < e`. Any vectors `v i k ∈ L_i` lifting
`b i k` are the image of an adapted splitting basis under a unit of the order of `𝓛`. Hence
they form an `E`-basis of `V` splitting `𝓛`, with `v i k` of index `i`, and `L_t` is the
direct sum over all `(i, k)` of the lattices `𝔭_E^{n(i,t)} v i k`, where `n(i,t)` is the least
integer `n` with `i + e n ≥ t`.
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped BigOperators

namespace Langlands.BushnellKutzko.RelativeSplitting

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  {π : 𝒪[F]} (hπ : Irreducible π)

local notation "𝔬E" => subfieldIntegers F E
local notation "kE" => ResidueField (subfieldIntegers F E)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
/-- A nonzero scalar `a` maps `L_i` into `L_{i + s(a)}`. -/
theorem smul_mem_shift {a : E} (ha : a ≠ 0) {i : ℤ} {v : V} (hv : v ∈ 𝓛.lattice i) :
    a • v ∈ 𝓛.lattice (i + StratumEquivalence.shift 𝓛 hL a) := by
  rw [StratumEquivalence.shift_of_ne_zero 𝓛 hL ha]
  exact (𝓛.mem_lattice_fieldShift E hL (Units.mk0 a ha) i).mpr hv

/-- A unit of the order of `𝓛` preserves every lattice in both directions. -/
theorem unit_apply_mem_iff {g : (Module.End E V)ˣ}
    (hg : g ∈ (𝓛.subfieldChain E hL).unitFiltration 0) (t : ℤ) (x : V) :
    (g : Module.End E V) x ∈ 𝓛.lattice t ↔ x ∈ 𝓛.lattice t := by
  obtain ⟨h1, h2⟩ := (𝓛.subfieldChain E hL).mem_unitFiltration_zero.mp hg
  constructor
  · intro hx
    have h3 := (𝓛.subfieldChain E hL).mem_order.mp h2 t _ hx
    rw [← Module.End.mul_apply, Units.inv_mul] at h3
    exact h3
  · intro hx
    exact (𝓛.subfieldChain E hL).mem_order.mp h1 t _ hx

variable {e f : ℕ} {w : Module.Basis (Fin f × Fin e) E V}
  (hw : Splits E 𝓛 w) (he : e = (𝓛.subfieldChain E hL).period)
  (hν : ∀ a i, 𝓛.index hπ (w (a, i)) = ((i : ℕ) : ℤ))

include hw he hν in
/-- **Lifts of the layer bases.** Let `e` be the period of `𝓛` over the integers of `E`, let
`w` be an `E`-basis of `V` indexed by `Fin f × Fin e` that splits `𝓛`, with `w (a, i)` of
index `i`, let `b i` be bases indexed by `Fin f` of the layers `L_i / L_{i+1}`, `0 ≤ i < e`,
and let `v i a ∈ L_i` have class `b i a` in `L_i / L_{i+1}`. Then some unit `g` of the order
of `𝓛` satisfies `g (w (a, i)) = v i a` for all `a, i`. -/
theorem exists_unit_of_lifts
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    (v : Fin e → Fin f → V)
    (hv : ∀ (i : Fin e) (a : Fin f), v i a ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ))
    (hvb : ∀ (i : Fin e) (a : Fin f),
      (𝓛.subfieldChain E hL).intervalMk _ _ (v i a) (hv i a) = b i a) :
    ∃ g : (Module.End E V)ˣ, g ∈ (𝓛.subfieldChain E hL).unitFiltration 0 ∧
      ∀ a i, (g : Module.End E V) (w (a, i)) = v i a := by
  classical
  choose Y hY using fun i => IntegralMatrices.map_residue_surjective (O := 𝔬E)
    ((transition 𝓛 hL hπ hw he hν b i)⁻¹)
  have hu₀ := blockUnit_mem_unitFiltration 𝓛 hL hπ hw hν Y
  have hmem (a : Fin f) (i : Fin e) : w (a, i) ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ) :=
    (𝓛.mem_iff_le_index hπ (w.ne_zero (a, i)) _).2 (hν a i).ge
  -- the block-diagonal unit maps `w (c, i)` to a lift of `b i c`
  have hexp (c : Fin f) (i : Fin e) : ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V)
      (w (c, i)) = ∑ a, (((Y i : Matrix (Fin f) (Fin f) 𝔬E) a c : 𝔬E) : E) • w (a, i) := by
    rw [blockUnit_val, blockEnd_apply, Matrix.toLin_self, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Matrix.blockDiagonal_apply_eq]
      rfl
    · intro i' _ hi'
      rw [Matrix.blockDiagonal_apply']
      simp only [hi', ↓reduceIte, zero_smul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hclass (c : Fin f) (i : Fin e) :
      v i c - ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) (w (c, i)) ∈
        𝓛.lattice (((i : ℕ) : ℤ) + 1) := by
    have humem : ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) (w (c, i)) ∈
        (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ) :=
      (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu₀ _ (hmem c i)
    have h1 : (𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1)
        (((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) (w (c, i))) humem = b i c := by
      have h2 : ∑ a, residue 𝔬E ((Y i : Matrix (Fin f) (Fin f) 𝔬E) a c) •
          adaptedLayerBasis 𝓛 hL hπ hw he hν i a =
          (𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1)
            (∑ a, (((Y i : Matrix (Fin f) (Fin f) 𝔬E) a c : 𝔬E) : E) • w (a, i))
            (Submodule.sum_mem _ fun a _ =>
              𝓛.subfieldInteger_smul_mem E hL _ _ (hmem a i)) := by
        rw [← sum_intervalMk 𝓛 hL Finset.univ _
          (fun a => (((Y i : Matrix (Fin f) (Fin f) 𝔬E) a c : 𝔬E) : E) • w (a, i))
          (fun a => 𝓛.subfieldInteger_smul_mem E hL _ _ (hmem a i))]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [adaptedLayerBasis_apply]
        exact residue_smul_intervalMk 𝓛 hL _ (hmem a i)
      have h3 : (𝓛.subfieldChain E hL).intervalMk ((i : ℕ) : ℤ) (((i : ℕ) : ℤ) + 1)
          (((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) (w (c, i))) humem =
          ∑ a, residue 𝔬E ((Y i : Matrix (Fin f) (Fin f) 𝔬E) a c) •
            adaptedLayerBasis 𝓛 hL hπ hw he hν i a := by
        rw [h2]
        refine ((𝓛.subfieldChain E hL).intervalMk_eq_iff _ _).mpr ?_
        rw [hexp, sub_self]
        exact Submodule.zero_mem _
      rw [h3]
      have h4 : ∀ a, residue 𝔬E ((Y i : Matrix (Fin f) (Fin f) 𝔬E) a c) =
          (adaptedLayerBasis 𝓛 hL hπ hw he hν i).repr (b i c) a := by
        intro a
        have h5 := congrArg (fun g : GeneralLinear f kE =>
          (g : Matrix (Fin f) (Fin f) kE) a c) (hY i)
        exact h5
      rw [Finset.sum_congr rfl (fun a _ => by rw [h4 a])]
      exact (adaptedLayerBasis 𝓛 hL hπ hw he hν i).sum_repr (b i c)
    have h6 := ((𝓛.subfieldChain E hL).intervalMk_eq_iff (hv i c) humem).mp
      ((hvb i c).trans h1.symm)
    exact h6
  -- the correction term
  let δ : Fin f × Fin e → V := fun j =>
    (((blockUnit w Y)⁻¹ : (Module.End E V)ˣ) : Module.End E V) (v j.2 j.1) - w j
  have hδ (c : Fin f) (i : Fin e) : δ (c, i) ∈ 𝓛.lattice (((i : ℕ) : ℤ) + 1) := by
    have h1 := (unit_apply_mem_iff 𝓛 hL
      (((𝓛.subfieldChain E hL).unitFiltration 0).inv_mem hu₀)
      (((i : ℕ) : ℤ) + 1) _).mpr (hclass c i)
    have h2 : (((blockUnit w Y)⁻¹ : (Module.End E V)ˣ) : Module.End E V)
        (v i c - ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) (w (c, i))) =
        δ (c, i) := by
      rw [map_sub, ← Module.End.mul_apply, Units.inv_mul]
      rfl
    rw [h2] at h1
    exact h1
  let h : Module.End E V := w.constr E δ
  have hh : h ∈ (𝓛.subfieldChain E hL).endFiltration 1 := by
    intro t x hx
    change h x ∈ 𝓛.lattice (t + 1)
    rw [show h x = ∑ j, w.equivFun x j • δ j from w.constr_apply_fintype E δ x]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨c, i⟩ := j
    by_cases hr : w.equivFun x (c, i) = 0
    · rw [hr, zero_smul]
      exact Submodule.zero_mem _
    · have h1 := (smul_mem_iff 𝓛 hL hπ hr (w.ne_zero (c, i)) t).mp
        (repr_smul_mem 𝓛 hw hx (c, i))
      rw [hν c i] at h1
      have h2 := smul_mem_shift 𝓛 hL hr (hδ c i)
      exact 𝓛.antitone (by omega) h2
  obtain ⟨k, hk, hkv⟩ := (𝓛.subfieldChain E hL).exists_mem_unitFiltration (n := 1) le_rfl
    (by exact_mod_cast hh)
  refine ⟨blockUnit w Y * k, ((𝓛.subfieldChain E hL).unitFiltration 0).mul_mem hu₀
    ((𝓛.subfieldChain E hL).unitFiltration_antitone (Nat.zero_le 1) hk), fun a i => ?_⟩
  rw [Units.val_mul, Module.End.mul_apply, hkv]
  change ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) (w (a, i) + h (w (a, i))) = _
  rw [show h (w (a, i)) = δ (a, i) from w.constr_basis E δ (a, i)]
  change ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V)
    (w (a, i) + ((((blockUnit w Y)⁻¹ : (Module.End E V)ˣ) : Module.End E V) (v i a) -
      w (a, i))) = _
  rw [add_sub_cancel, ← Module.End.mul_apply, Units.mul_inv]
  rfl

include hL in
/-- **Lifts of the layer bases form a splitting basis.** Let `e` be the period of `𝓛` over the
integers of `E`, `b i` bases indexed by `Fin f` of the layers `L_i / L_{i+1}`, `0 ≤ i < e`,
and `v i k ∈ L_i` vectors with class `b i k`. Then the `v i k` form an `E`-basis of `V` that
splits `𝓛`, and `v i k` has index `i`. -/
theorem exists_basis_of_lifts (he : e = (𝓛.subfieldChain E hL).period)
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    (v : Fin e → Fin f → V)
    (hv : ∀ (i : Fin e) (k : Fin f), v i k ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ))
    (hvb : ∀ (i : Fin e) (k : Fin f),
      (𝓛.subfieldChain E hL).intervalMk _ _ (v i k) (hv i k) = b i k) :
    ∃ B : Module.Basis (Fin e × Fin f) E V, (∀ i k, B (i, k) = v i k) ∧ Splits E 𝓛 B ∧
      ∀ (i : Fin e) (k : Fin f), 𝓛.index hπ (B (i, k)) = ((i : ℕ) : ℤ) := by
  obtain ⟨w, hw, -, hν, -⟩ := exists_adaptedBasis 𝓛 hL hπ 𝓛 hL he b
  obtain ⟨g, hg, hgw⟩ := exists_unit_of_lifts 𝓛 hL hπ hw he hν b v hv hvb
  let gE : V ≃ₗ[E] V := LinearEquiv.ofLinearMap (g : Module.End E V)
    ((g⁻¹ : (Module.End E V)ˣ) : Module.End E V)
    (by rw [← Module.End.mul_eq_comp, Units.mul_inv]; rfl)
    (by rw [← Module.End.mul_eq_comp, Units.inv_mul]; rfl)
  let B : Module.Basis (Fin e × Fin f) E V :=
    (w.map gE).reindex (Equiv.prodComm (Fin f) (Fin e))
  have hB (i : Fin e) (k : Fin f) : B (i, k) = (g : Module.End E V) (w (k, i)) := by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    rfl
  have hBv (i : Fin e) (k : Fin f) : B (i, k) = v i k := by rw [hB, hgw]
  refine ⟨B, hBv, ?_, ?_⟩
  · intro t c hc p
    obtain ⟨i, k⟩ := p
    have h1 : ∑ p : Fin e × Fin f, c p • B p =
        (g : Module.End E V) (∑ j : Fin f × Fin e, c (j.2, j.1) • w j) := by
      rw [map_sum, ← Equiv.sum_comp (Equiv.prodComm (Fin f) (Fin e))]
      refine Finset.sum_congr rfl fun j _ => ?_
      obtain ⟨a, i'⟩ := j
      rw [map_smul]
      change c (i', a) • B (i', a) = c (i', a) • (g : Module.End E V) (w (a, i'))
      rw [hB]
    rw [h1, unit_apply_mem_iff 𝓛 hL hg] at hc
    have h2 := hw t (fun j => c (j.2, j.1)) hc (k, i)
    rw [hB, ← map_smul, unit_apply_mem_iff 𝓛 hL hg]
    exact h2
  · intro i k
    have hne : B (i, k) ≠ 0 := B.ne_zero (i, k)
    refine 𝓛.index_eq_of_forall hπ hne fun t => ?_
    rw [hB, unit_apply_mem_iff 𝓛 hL hg, 𝓛.mem_iff_le_index hπ (w.ne_zero (k, i)), hν]

include hL in
/-- **The lattices in a basis of lifts.** Let `e` be the period of `𝓛` over the integers of
`E` (the criterion is false for other values of `e`). For an `E`-basis `B` of `V` indexed by
`Fin e × Fin f` that splits `𝓛`, with `B (i, k)` of index `i`, an irreducible element `ϖ` of
the integers of `E`, and `t ∈ ℤ`: `x ∈ L_t` if and only if every coordinate of `x` at `(i, k)` is
`a ϖ^n` for some integer `a` of `E` and some `n ∈ ℤ` with `t ≤ i + e n`. -/
theorem mem_lattice_iff_repr (he : e = (𝓛.subfieldChain E hL).period)
    {B : Module.Basis (Fin e × Fin f) E V} (hB : Splits E 𝓛 B)
    (hBν : ∀ (i : Fin e) (k : Fin f), 𝓛.index hπ (B (i, k)) = ((i : ℕ) : ℤ))
    {ϖ : 𝔬E} (hϖ : Irreducible ϖ) (t : ℤ) (x : V) :
    x ∈ 𝓛.lattice t ↔ ∀ (i : Fin e) (k : Fin f), ∃ (n : ℤ) (a : 𝔬E),
      t ≤ ((i : ℕ) : ℤ) + (e : ℤ) * n ∧ B.repr x (i, k) = (a : E) * (ϖ : E) ^ n := by
  have hpos : (0 : ℤ) < (e : ℤ) := by
    rw [he]
    exact_mod_cast (𝓛.subfieldChain E hL).period_pos
  have hper : ((𝓛.subfieldChain E hL).period : ℤ) = (e : ℤ) := by rw [he]
  have hϖ0 : (ϖ : E) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  rw [mem_lattice_iff 𝓛 hB]
  constructor
  · intro hx i k
    by_cases hr : B.repr x (i, k) = 0
    · refine ⟨max t 0, 0, ?_, ?_⟩
      · have h1 : max t 0 ≤ (e : ℤ) * max t 0 := le_mul_of_one_le_left (le_max_right _ _) hpos
        have h2 := le_max_left t 0
        have h3 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := Int.natCast_nonneg _
        omega
      · rw [hr]
        simp
    · obtain ⟨n, u, hu, hs⟩ := exists_factorization 𝓛 hL hϖ hr
      refine ⟨n, (u : 𝔬E), ?_, hu⟩
      have h1 := (smul_mem_iff 𝓛 hL hπ hr (B.ne_zero (i, k)) t).mp (hx (i, k))
      rw [hBν, hs, hper] at h1
      linarith
  · intro h p
    obtain ⟨i, k⟩ := p
    obtain ⟨n, a, hn, ha⟩ := h i k
    by_cases hr : B.repr x (i, k) = 0
    · rw [hr, zero_smul]
      exact Submodule.zero_mem _
    · rw [smul_mem_iff 𝓛 hL hπ hr (B.ne_zero (i, k)), hBν, ha]
      have ha0 : (a : E) ≠ 0 := by
        intro h0
        apply hr
        rw [ha, h0, zero_mul]
      rw [shift_mul 𝓛 hL ha0 (zpow_ne_zero n hϖ0), shift_zpow 𝓛 hL hϖ, hper]
      have h1 := shift_nonneg_of_integer 𝓛 hL a
      linarith

end Langlands.BushnellKutzko.RelativeSplitting
