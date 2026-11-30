import Langlands.BushnellKutzko.RelativeSplittingBlocks

/-! # A dichotomy for two lattice chains normalized by one field

Let `𝓛`, `𝓛'` be lattice chains normalized by `E`, with `U(𝓛)` the `E`-linear units of the
order of `𝓛` and `φ` its layer reduction. Either `U(𝓛)` contains, for some factor `i` and some
proper cut `0 < r < f`, elements congruent to `1` modulo the radical of the order of `𝓛'`
whose layer reductions are all conjugates `g (1 + corner) g⁻¹` of the unipotent radical of the
parabolic of type `(r, f - r)` in the factor `i`; or there is an adapted splitting basis of
`𝓛` whose indices in `𝓛'` are constant on every block, and then the block-diagonal integral
units lie in `U(𝓛) ∩ U(𝓛')` and have arbitrary layer reduction.
-/

noncomputable section

open ValuativeRel IsLocalRing
open scoped BigOperators

namespace Langlands.BushnellKutzko.RelativeSplitting

universe uF uE uV

/-- An antitone, nonconstant integer function on `Fin f` has a cut `0 < r < f` across which
it drops strictly. -/
theorem exists_cut {f : ℕ} {ν : Fin f → ℤ} (h : Antitone ν) (hne : ∃ a c, ν a ≠ ν c) :
    ∃ r : ℕ, 0 < r ∧ r < f ∧ ∀ a c : Fin f, (a : ℕ) < r → r ≤ (c : ℕ) → ν c < ν a := by
  classical
  obtain ⟨a, c, hac⟩ := hne
  have hf : 0 < f := a.pos
  have hle (x : Fin f) : ν x ≤ ν ⟨0, hf⟩ := h (Fin.mk_le_of_le_val (Nat.zero_le _))
  have hex : ∃ r, ∃ hr : r < f, ν ⟨r, hr⟩ < ν ⟨0, hf⟩ := by
    by_contra hcon
    push Not at hcon
    have h1 := le_antisymm (hle a) (hcon a a.2)
    have h2 := le_antisymm (hle c) (hcon c c.2)
    exact hac (h1.trans h2.symm)
  obtain ⟨hr, hlt⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hr, ?_⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 : (⟨Nat.find hex, hr⟩ : Fin f) = ⟨0, hf⟩ := Fin.ext h0
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  · intro a' c' ha' hc'
    have h1 : ν ⟨0, hf⟩ ≤ ν a' := by
      have h2 := Nat.find_min hex ha'
      push Not at h2
      exact h2 a'.2
    have h2 : ν c' ≤ ν ⟨Nat.find hex, hr⟩ := h (Fin.mk_le_of_le_val hc')
    omega

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  {π : 𝒪[F]} (hπ : Irreducible π)

local notation "𝔬E" => subfieldIntegers F E
local notation "kE" => ResidueField (subfieldIntegers F E)

variable {e f : ℕ} {w : Module.Basis (Fin f × Fin e) E V}
  (hw : Splits E 𝓛 w) (he : e = (𝓛.subfieldChain E hL).period)
  (hν : ∀ a i, 𝓛.index hπ (w (a, i)) = ((i : ℕ) : ℤ))
  (𝓛' : LatticeChain 𝒪[F] F V) (hL' : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛'.stabilizer)
  (hw' : Splits E 𝓛' w)

include hw he hν hL' hw' in
/-- **Unipotent elements across a cut.** Let `w` be an adapted splitting basis of `𝓛` that
also splits `𝓛'`, and suppose that in the block `i` the indices in `𝓛'` drop strictly across
the cut `r`. Then every conjugate by `transition i` of a corner unipotent `1 + corner(Z)` in
the factor `i` is the layer reduction of an element of `U(𝓛)` congruent to `1` modulo the
radical of the order of `𝓛'`. -/
theorem exists_unipotent (i : Fin e) {r : ℕ}
    (hcut : ∀ a c : Fin f, (a : ℕ) < r → r ≤ (c : ℕ) →
      𝓛'.index hπ (w (c, i)) < 𝓛'.index hπ (w (a, i)))
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    (Z : Matrix (Fin f) (Fin f) kE) :
    ∃ u : (𝓛.subfieldChain E hL).unitFiltration 0,
      (((u : (Module.End E V)ˣ) : Module.End E V) - 1).restrictScalars F ∈
        𝓛'.endFiltration 1 ∧
      φ u = Pi.mulSingle i (transition 𝓛 hL hπ hw he hν b i * LevelZero.cornerU r Z *
        (transition 𝓛 hL hπ hw he hν b i)⁻¹) := by
  classical
  choose ℓ hℓ using fun x : kE => residue_surjective (R := 𝔬E) x
  let N : Matrix (Fin f) (Fin f) 𝔬E :=
    Matrix.of fun a c => if (a : ℕ) < r ∧ r ≤ (c : ℕ) then ℓ (Z a c) else 0
  have hN (a c : Fin f) : N a c = if (a : ℕ) < r ∧ r ≤ (c : ℕ) then ℓ (Z a c) else 0 := rfl
  have hNN : N * N = 0 := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [hN a k, hN k c]
    by_cases h1 : (a : ℕ) < r ∧ r ≤ (k : ℕ)
    · by_cases h2 : (k : ℕ) < r ∧ r ≤ (c : ℕ)
      · omega
      · simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]
  let Y₀ : GeneralLinear f 𝔬E :=
    ⟨1 + N, 1 - N, by rw [mul_sub, add_mul, add_mul, hNN]; simp,
      by rw [sub_mul, mul_add, mul_add, hNN]; simp⟩
  have hY₀ : (Y₀ : Matrix (Fin f) (Fin f) 𝔬E) = 1 + N := rfl
  let Y : Fin e → GeneralLinear f 𝔬E := Pi.mulSingle i Y₀
  refine ⟨⟨blockUnit w Y, blockUnit_mem_unitFiltration 𝓛 hL hπ hw hν Y⟩, ?_, ?_⟩
  · have h1 : ((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) - 1 =
        blockEnd w (fun i' => (Y i' : Matrix (Fin f) (Fin f) 𝔬E) - 1) := by
      rw [blockUnit_val]
      have h2 : (fun i' => (Y i' : Matrix (Fin f) (Fin f) 𝔬E) - 1) =
          (fun i' => (Y i' : Matrix (Fin f) (Fin f) 𝔬E)) - 1 := rfl
      rw [h2, map_sub, map_one]
    change (((blockUnit w Y : (Module.End E V)ˣ) : Module.End E V) - 1).restrictScalars F ∈ _
    rw [h1]
    refine blockEnd_mem_endFiltration 𝓛' hL' hπ hw' _ 1 fun i' a c hne => ?_
    by_cases hi : i' = i
    · subst hi
      have hY : (Y i' : Matrix (Fin f) (Fin f) 𝔬E) - 1 = N := by
        simp only [Y, Pi.mulSingle_eq_same, hY₀, add_sub_cancel_left]
      rw [hY, hN] at hne
      by_cases hcond : (a : ℕ) < r ∧ r ≤ (c : ℕ)
      · have h3 := hcut a c hcond.1 hcond.2
        omega
      · simp only [hcond, ↓reduceIte, ne_eq, not_true_eq_false] at hne
    · have hY : (Y i' : Matrix (Fin f) (Fin f) 𝔬E) - 1 = 0 := by
        simp only [Y, Pi.mulSingle_eq_of_ne hi, Units.val_one, sub_self]
      rw [hY] at hne
      exact absurd rfl hne
  · funext i'
    rw [layerReduction_blockUnit 𝓛 hL hπ hw he hν hφ Y i']
    by_cases hi : i' = i
    · subst hi
      rw [Pi.mulSingle_eq_same]
      have h1 : Matrix.GeneralLinearGroup.map (residue 𝔬E) (Y i') = LevelZero.cornerU r Z := by
        apply Units.ext
        ext a c
        have h2 : Y i' = Y₀ := by simp only [Y, Pi.mulSingle_eq_same]
        rw [h2, LevelZero.coe_cornerU]
        change residue 𝔬E ((Y₀ : Matrix (Fin f) (Fin f) 𝔬E) a c) = _
        rw [hY₀, Matrix.add_apply, RingHom.map_add, Matrix.add_apply,
          LevelZero.cornerMat_apply, hN]
        congr 1
        · by_cases hac : a = c
          · subst hac
            rw [Matrix.one_apply_eq, Matrix.one_apply_eq, RingHom.map_one]
          · rw [Matrix.one_apply_ne hac, Matrix.one_apply_ne hac, RingHom.map_zero]
        · by_cases hcond : (a : ℕ) < r ∧ r ≤ (c : ℕ)
          · simp only [hcond, and_self, ↓reduceIte, hℓ]
          · simp only [hcond, ↓reduceIte]
            exact RingHom.map_zero _
      rw [h1]
    · rw [Pi.mulSingle_eq_of_ne hi]
      have h1 : Y i' = 1 := by simp only [Y, Pi.mulSingle_eq_of_ne hi]
      rw [h1, map_one, mul_one, mul_inv_cancel]

include hw he hν hL' hw' in
/-- **Block-diagonal units with prescribed reduction.** Let `w` be an adapted splitting basis
of `𝓛` that also splits `𝓛'`, with indices in `𝓛'` constant on every block. Then every element
of `GL_f(k_E)^e` is the layer reduction of an element of `U(𝓛)` that preserves `𝓛'` together
with its inverse. -/
theorem exists_layerReduction_eq
    (hconst : ∀ i a c, 𝓛'.index hπ (w (c, i)) = 𝓛'.index hπ (w (a, i)))
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ)
    (m : Fin e → GeneralLinear f kE) :
    ∃ u : (𝓛.subfieldChain E hL).unitFiltration 0,
      ((u : (Module.End E V)ˣ) : Module.End E V).restrictScalars F ∈ 𝓛'.endFiltration 0 ∧
      (((u : (Module.End E V)ˣ)⁻¹ : (Module.End E V)ˣ) : Module.End E V).restrictScalars F ∈
        𝓛'.endFiltration 0 ∧
      φ u = m := by
  choose Y hY using fun i => IntegralMatrices.map_residue_surjective (O := 𝔬E)
    ((transition 𝓛 hL hπ hw he hν b i)⁻¹ * m i * transition 𝓛 hL hπ hw he hν b i)
  have h := blockUnit_mem_endFiltration_zero 𝓛' hL' hπ hw' hconst Y
  refine ⟨⟨blockUnit w Y, blockUnit_mem_unitFiltration 𝓛 hL hπ hw hν Y⟩, h.1, h.2, ?_⟩
  funext i
  rw [layerReduction_blockUnit 𝓛 hL hπ hw he hν hφ Y i, hY i]
  group

/-- **Dichotomy.** For two chains `𝓛`, `𝓛'` normalized by `E` and a layer reduction `φ` of
`U(𝓛)`: either some factor `i` and cut `0 < r < f` admit, for every `Z`, an element of `U(𝓛)`
congruent to `1` modulo the radical of the order of `𝓛'` with layer reduction
`g (1 + corner(Z)) g⁻¹` in the factor `i`; or there is an adapted splitting basis of `𝓛`
splitting `𝓛'` whose indices in `𝓛'` are constant on every block. -/
theorem dichotomy (he : e = (𝓛.subfieldChain E hL).period)
    (𝓛' : LatticeChain 𝒪[F] F V) (hL' : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛'.stabilizer)
    {b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ))}
    {φ : (𝓛.subfieldChain E hL).unitFiltration 0 →* (Fin e → GeneralLinear f kE)}
    (hφ : IsLayerReduction (𝓛.subfieldChain E hL) ((𝓛.subfieldChain E hL).unitFiltration 0)
      (fun _ hu i _ hv =>
        (𝓛.subfieldChain E hL).apply_mem_lattice_of_mem_unitFiltration hu i hv) b φ) :
    (∃ (i : Fin e) (r : ℕ) (g : GeneralLinear f kE), 0 < r ∧ r < f ∧
        ∀ Z : Matrix (Fin f) (Fin f) kE, ∃ u : (𝓛.subfieldChain E hL).unitFiltration 0,
          (((u : (Module.End E V)ˣ) : Module.End E V) - 1).restrictScalars F ∈
            𝓛'.endFiltration 1 ∧
          φ u = Pi.mulSingle i (g * LevelZero.cornerU r Z * g⁻¹)) ∨
    (∃ w : Module.Basis (Fin f × Fin e) E V, Splits E 𝓛 w ∧ Splits E 𝓛' w ∧
        (∀ a i, 𝓛.index hπ (w (a, i)) = ((i : ℕ) : ℤ)) ∧
        ∀ i a c, 𝓛'.index hπ (w (c, i)) = 𝓛'.index hπ (w (a, i))) := by
  obtain ⟨w, hw, hw', hν, hanti⟩ := exists_adaptedBasis 𝓛 hL hπ 𝓛' hL' he b
  by_cases hc : ∀ i a c, 𝓛'.index hπ (w (c, i)) = 𝓛'.index hπ (w (a, i))
  · exact Or.inr ⟨w, hw, hw', hν, hc⟩
  · push Not at hc
    obtain ⟨i, a, c, hac⟩ := hc
    obtain ⟨r, hr0, hrf, hcut⟩ := exists_cut (hanti i) ⟨c, a, hac⟩
    exact Or.inl ⟨i, r, transition 𝓛 hL hπ hw he hν b i, hr0, hrf, fun Z =>
      exists_unipotent 𝓛 hL hπ hw he hν 𝓛' hL' hw' i hcut hφ Z⟩

end Langlands.BushnellKutzko.RelativeSplitting
