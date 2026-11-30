import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerCoordinates

/-! # The idempotent of a cut of the layers of a lattice chain

The projection to the adapted basis vectors before a cut preserves the lattice chain.
On each successive layer, one of the projection and its complement acts by zero.
For a centralizer lattice chain the projection also gives an `F`-linear idempotent.
-/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uK uE uV uI

section Corners

variable {F : Type uF} [Field F] [ValuativeRel F] {V : Type uV} [AddCommGroup V] [Module F V]

/-- **Radical corners from single jumps.** Let `ε` preserve every lattice of a chain `L`, and
suppose that at each step `L_i ⊇ L_{i+1}` either `ε` or `1 - ε` maps `L_i` into `L_{i+1}`. Then
for every `x ∈ 𝔄(L)` the corners `ε x (1 - ε)` and `(1 - ε) x ε` lie in `End^1(L)`. -/
theorem offDiagonal_mem_of_jump (L : LatticeChain 𝒪[F] F V) {ε : Module.End F V}
    (hε : ∀ i, ∀ v ∈ L.lattice i, ε v ∈ L.lattice i)
    (hjump : ∀ i, (∀ v ∈ L.lattice i, ε v ∈ L.lattice (i + 1)) ∨
      (∀ v ∈ L.lattice i, (1 - ε) v ∈ L.lattice (i + 1)))
    {x : Module.End F V} (hx : x ∈ L.order) :
    ε * x * (1 - ε) ∈ L.endFiltration 1 ∧ (1 - ε) * x * ε ∈ L.endFiltration 1 := by
  have hxL : ∀ {i : ℤ} {v : V}, v ∈ L.lattice i → x v ∈ L.lattice i := fun hv =>
    (LatticeChain.mem_order L).mp hx _ _ hv
  have hfL : ∀ {i : ℤ} {v : V}, v ∈ L.lattice i → (1 - ε) v ∈ L.lattice i := fun hv => by
    rw [LinearMap.sub_apply, Module.End.one_apply]
    exact sub_mem hv (hε _ _ hv)
  constructor
  · intro i v hv
    change ε (x ((1 - ε) v)) ∈ L.lattice (i + 1)
    rcases hjump i with h | h
    · exact h _ (hxL (hfL hv))
    · exact hε _ _ (hxL (h v hv))
  · intro i v hv
    change (1 - ε) (x (ε v)) ∈ L.lattice (i + 1)
    rcases hjump i with h | h
    · exact hfL (hxL (h v hv))
    · exact h _ (hxL (hε _ _ hv))

end Corners

section Cut

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type uV} [AddCommGroup V] [Module K V]
  (L : LatticeChain 𝒪[K] K V) {d : Fin L.period → ℕ}
  (b : ∀ i : Fin L.period, Module.Basis (Fin (d i)) 𝓀[K] (L.Layer ((i : ℕ) : ℤ)))
  {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
  {ι : Type uI} [Fintype ι] [DecidableEq ι] (ν : ι ≃ Σ i : Fin L.period, Fin (d i))

/-- The indicator of the coordinates lying in the layers before `j`. -/
def cutIndicator (j : ℕ) (c : ι) : K := if ((ν c).1 : ℕ) < j then 1 else 0

/-- The projection, in the reindexed adapted basis, onto the coordinates of the layers
before `j`. -/
def cutIdem (j : ℕ) : Module.End K V :=
  Matrix.toLin (coordBasis L b hϖ ν) (coordBasis L b hϖ ν)
    (Matrix.diagonal (cutIndicator L ν j))

omit [Fintype ι] [DecidableEq ι] in
theorem coordBasis_repr (v : V) (c : ι) :
    (coordBasis L b hϖ ν).repr v c = (adaptedBasis L b hϖ).repr v (ν c) := by
  simp [coordBasis]

theorem repr_cutIdem (j : ℕ) (v : V) (c : ι) :
    (coordBasis L b hϖ ν).repr (cutIdem L b hϖ ν j v) c =
      if ((ν c).1 : ℕ) < j then (coordBasis L b hϖ ν).repr v c else 0 := by
  rw [cutIdem, Matrix.toLin_apply, Module.Basis.repr_sum_self, Matrix.mulVec_diagonal,
    cutIndicator]
  split_ifs <;> simp

theorem cutIdem_apply_basis (j : ℕ) (c : ι) :
    cutIdem L b hϖ ν j (coordBasis L b hϖ ν c) =
      if ((ν c).1 : ℕ) < j then coordBasis L b hϖ ν c else 0 := by
  apply (coordBasis L b hϖ ν).ext_elem
  intro c'
  rw [repr_cutIdem, Module.Basis.repr_self]
  by_cases hcc : c = c'
  · subst hcc
    split_ifs <;> simp
  · split_ifs <;> simp [hcc]

theorem isIdempotentElem_cutIdem (j : ℕ) : IsIdempotentElem (cutIdem L b hϖ ν j) := by
  apply (coordBasis L b hϖ ν).ext
  intro c
  change cutIdem L b hϖ ν j (cutIdem L b hϖ ν j (coordBasis L b hϖ ν c)) = _
  by_cases h : ((ν c).1 : ℕ) < j
  · simp [cutIdem_apply_basis, h]
  · simp [cutIdem_apply_basis, h]

omit [Fintype ι] [DecidableEq ι] in
/-- Membership in `L_i`, `0 ≤ i ≤ e`, in the reindexed coordinates. -/
theorem mem_lattice_iff_coord {i : ℕ} (hi : i ≤ L.period) (v : V) :
    v ∈ L.lattice (i : ℤ) ↔ ∀ c, valuation K ((coordBasis L b hϖ ν).repr v c) ≤ 1 ∧
      (((ν c).1 : ℕ) < i → valuation K ((coordBasis L b hϖ ν).repr v c) < 1) := by
  rw [mem_lattice_iff_repr L b hϖ hi v]
  constructor
  · intro h c
    rw [coordBasis_repr]
    exact h (ν c)
  · intro h p
    have := h (ν.symm p)
    rwa [coordBasis_repr, Equiv.apply_symm_apply] at this

theorem cutIdem_mem {i : ℕ} (hi : i ≤ L.period) (j : ℕ) {v : V} (hv : v ∈ L.lattice (i : ℤ)) :
    cutIdem L b hϖ ν j v ∈ L.lattice (i : ℤ) := by
  rw [mem_lattice_iff_coord L b hϖ ν hi] at hv ⊢
  intro c
  rw [repr_cutIdem]
  split_ifs
  · exact hv c
  · simp

theorem sub_cutIdem_mem_succ {i j : ℕ} (hie : i < L.period) (hij : i < j) {v : V}
    (hv : v ∈ L.lattice (i : ℤ)) :
    v - cutIdem L b hϖ ν j v ∈ L.lattice ((i : ℤ) + 1) := by
  have hv' := (mem_lattice_iff_coord L b hϖ ν hie.le v).mp hv
  have key : v - cutIdem L b hϖ ν j v ∈ L.lattice ((i + 1 : ℕ) : ℤ) := by
    rw [mem_lattice_iff_coord L b hϖ ν hie]
    intro c
    rw [map_sub, Finsupp.sub_apply, repr_cutIdem]
    split_ifs with h
    · simp
    · rw [sub_zero]
      refine ⟨(hv' c).1, fun hc => ?_⟩
      omega
  exact_mod_cast key

theorem cutIdem_mem_succ {i j : ℕ} (hie : i < L.period) (hji : j ≤ i) {v : V}
    (hv : v ∈ L.lattice (i : ℤ)) :
    cutIdem L b hϖ ν j v ∈ L.lattice ((i : ℤ) + 1) := by
  have hv' := (mem_lattice_iff_coord L b hϖ ν hie.le v).mp hv
  have key : cutIdem L b hϖ ν j v ∈ L.lattice ((i + 1 : ℕ) : ℤ) := by
    rw [mem_lattice_iff_coord L b hϖ ν hie]
    intro c
    rw [repr_cutIdem]
    split_ifs with h
    · exact ⟨(hv' c).1, fun _ => (hv' c).2 (by omega)⟩
    · simp
  exact_mod_cast key

/-- The complement of the cut idempotent carries `L_0` into `L_j`. -/
theorem sub_cutIdem_mem_of_zero {j : ℕ} (hj : j ≤ L.period) {v : V}
    (hv : v ∈ L.lattice ((0 : ℕ) : ℤ)) :
    v - cutIdem L b hϖ ν j v ∈ L.lattice (j : ℤ) := by
  have hv' := (mem_lattice_iff_coord L b hϖ ν (Nat.zero_le _) v).mp hv
  rw [mem_lattice_iff_coord L b hϖ ν hj]
  intro c
  rw [map_sub, Finsupp.sub_apply, repr_cutIdem]
  split_ifs with h
  · simp
  · rw [sub_zero]
    exact ⟨(hv' c).1, fun hc => absurd hc h⟩

/-- The cut idempotent followed by division by the uniformizer carries `L_j` into `L_0`. -/
theorem inv_smul_cutIdem_mem {j : ℕ} (hj : j ≤ L.period) {w : V}
    (hw : w ∈ L.lattice (j : ℤ)) :
    ((ϖ : K)⁻¹) • cutIdem L b hϖ ν j w ∈ L.lattice ((0 : ℕ) : ℤ) := by
  have hw' := (mem_lattice_iff_coord L b hϖ ν hj w).mp hw
  rw [mem_lattice_iff_coord L b hϖ ν (Nat.zero_le _)]
  intro c
  refine ⟨?_, fun hc => absurd hc (Nat.not_lt_zero _)⟩
  rw [map_smul, Finsupp.smul_apply, repr_cutIdem, smul_eq_mul]
  split_ifs with h
  · exact val_uniformizer_inv_mul_le_one hϖ ((hw' c).2 h)
  · simp

include hϖ in
/-- A `K`-linear map carrying `L_{i₀}` into `L_{i₀ + n}` for the residue `i₀` of `i` modulo the
period carries `L_i` into `L_{i + n}`. -/
theorem mapsTo_of_emod (x : Module.End K V) (n : ℤ) (i : ℤ)
    (h : ∀ v ∈ L.lattice (((i % (L.period : ℤ)).toNat : ℕ) : ℤ),
      x v ∈ L.lattice ((((i % (L.period : ℤ)).toNat : ℕ) : ℤ) + n)) :
    ∀ v ∈ L.lattice i, x v ∈ L.lattice (i + n) := by
  intro v hv
  have hepos : (0 : ℤ) < L.period := by have := L.period_pos; omega
  have hj0 : 0 ≤ i % (L.period : ℤ) := Int.emod_nonneg _ hepos.ne'
  have hij : i % (L.period : ℤ) + L.period * (i / (L.period : ℤ)) = i := Int.emod_add_mul_ediv i _
  have hv' : (ϖ : K) ^ (-(i / (L.period : ℤ))) • v ∈
      L.lattice (((i % (L.period : ℤ)).toNat : ℕ) : ℤ) := by
    rw [L.zpow_smul_mem_iff hϖ, Int.toNat_of_nonneg hj0]
    convert hv using 2
    linarith
  have h' := h _ hv'
  rw [map_smul, L.zpow_smul_mem_iff hϖ, Int.toNat_of_nonneg hj0] at h'
  convert h' using 2
  linarith

include hϖ in
theorem cutIdem_mem_lattice (j : ℕ) (i : ℤ) {v : V} (hv : v ∈ L.lattice i) :
    cutIdem L b hϖ ν j v ∈ L.lattice i := by
  have hepos : (0 : ℤ) < L.period := by have := L.period_pos; omega
  have hlt : (i % (L.period : ℤ)).toNat < L.period := by
    have := Int.emod_lt_of_pos i hepos
    omega
  have h := mapsTo_of_emod L hϖ (cutIdem L b hϖ ν j) 0 i (fun w hw => by
    rw [add_zero]
    exact cutIdem_mem L b hϖ ν hlt.le j hw) v hv
  rwa [add_zero] at h

include hϖ in
/-- **Single jumps.** At each step `L_i ⊇ L_{i+1}` of the chain, either the cut idempotent or its
complement maps `L_i` into `L_{i+1}`. -/
theorem cutIdem_jump (j : ℕ) (i : ℤ) :
    (∀ v ∈ L.lattice i, cutIdem L b hϖ ν j v ∈ L.lattice (i + 1)) ∨
      (∀ v ∈ L.lattice i, (1 - cutIdem L b hϖ ν j) v ∈ L.lattice (i + 1)) := by
  have hepos : (0 : ℤ) < L.period := by have := L.period_pos; omega
  have hlt : (i % (L.period : ℤ)).toNat < L.period := by
    have := Int.emod_lt_of_pos i hepos
    omega
  by_cases hij : (i % (L.period : ℤ)).toNat < j
  · right
    exact mapsTo_of_emod L hϖ _ 1 i (fun w hw => by
      rw [LinearMap.sub_apply, Module.End.one_apply]
      exact sub_cutIdem_mem_succ L b hϖ ν hlt hij hw)
  · left
    exact mapsTo_of_emod L hϖ _ 1 i (fun w hw =>
      cutIdem_mem_succ L b hϖ ν hlt (by omega) hw)

end Cut

section Coordinates

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
  (𝓛 : LatticeChain 𝒪[F] F V) (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  (a : (𝓛.subfieldChain E hE).CuspidalLayerData) {m : ℕ} (hV : Module.finrank E V = m + 1)

local notation "C" => centralizerChain φ hφ 𝓛 hE
local notation "a'" => transportLayerData φ hφ 𝓛 hE a

/-- The `E`-linear projection onto the span of the basis vectors of `centralizerToAut` lying in
the layers before `j`. -/
def cutE (j : ℕ) : Module.End E V :=
  cutIdem (C) (a').basis (unif_irreducible (F := E)) (layerEquivV hV (a')) j

/-- The cut idempotent as an `F`-linear endomorphism. -/
def cutF (j : ℕ) : Module.End F V := (cutE φ hφ 𝓛 hE a hV j).restrictScalars F

theorem cutF_apply (j : ℕ) (v : V) : cutF φ hφ 𝓛 hE a hV j v = cutE φ hφ 𝓛 hE a hV j v := rfl

theorem isIdempotentElem_cutF (j : ℕ) : IsIdempotentElem (cutF φ hφ 𝓛 hE a hV j) := by
  have h := isIdempotentElem_cutIdem (C) (a').basis (unif_irreducible (F := E))
    (layerEquivV hV (a')) j
  apply LinearMap.ext
  intro v
  exact LinearMap.congr_fun h v

theorem cutF_smul (j : ℕ) (c : E) (v : V) :
    cutF φ hφ 𝓛 hE a hV j (c • v) = c • cutF φ hφ 𝓛 hE a hV j v :=
  (cutE φ hφ 𝓛 hE a hV j).map_smul c v

theorem cutF_mem_lattice (j : ℕ) (i : ℤ) {v : V} (hv : v ∈ 𝓛.lattice i) :
    cutF φ hφ 𝓛 hE a hV j v ∈ 𝓛.lattice i :=
  cutIdem_mem_lattice (C) (a').basis (unif_irreducible (F := E)) (layerEquivV hV (a')) j i hv

theorem cutF_mem_order (j : ℕ) : cutF φ hφ 𝓛 hE a hV j ∈ 𝓛.order :=
  (LatticeChain.mem_order 𝓛).mpr fun i _ hv => cutF_mem_lattice φ hφ 𝓛 hE a hV j i hv

/-- **Radical corners of the cut idempotent.** -/
theorem cutF_offDiagonal (j : ℕ) {x : Module.End F V} (hx : x ∈ 𝓛.order) :
    cutF φ hφ 𝓛 hE a hV j * x * (1 - cutF φ hφ 𝓛 hE a hV j) ∈ 𝓛.endFiltration 1 ∧
      (1 - cutF φ hφ 𝓛 hE a hV j) * x * cutF φ hφ 𝓛 hE a hV j ∈ 𝓛.endFiltration 1 := by
  refine offDiagonal_mem_of_jump 𝓛 (fun i _ hv => cutF_mem_lattice φ hφ 𝓛 hE a hV j i hv)
    (fun i => ?_) hx
  rcases cutIdem_jump (C) (a').basis (unif_irreducible (F := E)) (layerEquivV hV (a')) j i
    with h | h
  · exact Or.inl fun v hv => h v hv
  · exact Or.inr fun v hv => h v hv

/-- **The upper corner divided by a uniformizer of `E` preserves `L_0`.** Let `Y ∈ 𝔄` satisfy
`Y ε = 0` and `ε Y = Y` for the cut idempotent `ε` of a cut `j ≤ e`. Then
`v ↦ ϖ_E⁻¹ Y v` carries `L_0` into itself. -/
theorem inv_smul_corner_mem {j : ℕ} (hj : j ≤ (C).period) {Y : Module.End F V}
    (hY : Y ∈ 𝓛.order) (hYε : Y * cutF φ hφ 𝓛 hE a hV j = 0)
    (hεY : cutF φ hφ 𝓛 hE a hV j * Y = Y) {v : V} (hv : v ∈ 𝓛.lattice 0) :
    (((unif E : 𝒪[E]) : E)⁻¹) • Y v ∈ 𝓛.lattice 0 := by
  have h1 : v - cutE φ hφ 𝓛 hE a hV j v ∈ 𝓛.lattice (j : ℤ) :=
    sub_cutIdem_mem_of_zero (C) (a').basis (unif_irreducible (F := E)) (layerEquivV hV (a')) hj
      (by exact_mod_cast hv)
  have h2 : Y v = Y (v - cutE φ hφ 𝓛 hE a hV j v) := by
    rw [map_sub]
    have := LinearMap.congr_fun hYε v
    rw [Module.End.mul_apply, LinearMap.zero_apply, cutF_apply] at this
    rw [this, sub_zero]
  have h3 : Y v ∈ 𝓛.lattice (j : ℤ) := by
    rw [h2]
    exact (LatticeChain.mem_order 𝓛).mp hY _ _ h1
  have h4 : Y v = cutE φ hφ 𝓛 hE a hV j (Y v) := by
    have := LinearMap.congr_fun hεY v
    rw [Module.End.mul_apply, cutF_apply] at this
    exact this.symm
  rw [h4]
  have h5 := inv_smul_cutIdem_mem (C) (a').basis (unif_irreducible (F := E))
    (layerEquivV hV (a')) hj (w := Y v) h3
  exact_mod_cast h5

theorem cutF_ne_zero {j : ℕ} (hj : 0 < j) : cutF φ hφ 𝓛 hE a hV j ≠ 0 := by
  intro h0
  have hp : 0 < (C).period := (C).period_pos
  let c := (layerEquivV hV (a')).symm ⟨⟨0, hp⟩, ⟨0, layerRank_posV (a') _⟩⟩
  have hc := cutIdem_apply_basis (C) (a').basis (unif_irreducible (F := E))
    (layerEquivV hV (a')) j c
  have hlayer : (((layerEquivV hV (a')) c).1 : ℕ) = 0 := by
    simp [c]
  have hlt : (((layerEquivV hV (a')) c).1 : ℕ) < j := by omega
  simp only [hlt, ↓reduceIte] at hc
  have h1 : cutF φ hφ 𝓛 hE a hV j (coordBasis (C) (a').basis (unif_irreducible (F := E))
      (layerEquivV hV (a')) c) = 0 := by rw [h0]; rfl
  rw [cutF_apply] at h1
  exact (coordBasis (C) (a').basis (unif_irreducible (F := E)) (layerEquivV hV (a'))).ne_zero c
    (hc.symm.trans h1)

theorem cutF_ne_one {j : ℕ} (hj : j < (C).period) : cutF φ hφ 𝓛 hE a hV j ≠ 1 := by
  intro h1
  let c := (layerEquivV hV (a')).symm ⟨⟨j, hj⟩, ⟨0, layerRank_posV (a') _⟩⟩
  have hc := cutIdem_apply_basis (C) (a').basis (unif_irreducible (F := E))
    (layerEquivV hV (a')) j c
  have hlayer : (((layerEquivV hV (a')) c).1 : ℕ) = j := by
    simp [c]
  have hnlt : ¬ (((layerEquivV hV (a')) c).1 : ℕ) < j := by omega
  simp only [hnlt, ↓reduceIte] at hc
  have h2 : cutF φ hφ 𝓛 hE a hV j (coordBasis (C) (a').basis (unif_irreducible (F := E))
      (layerEquivV hV (a')) c) = coordBasis (C) (a').basis (unif_irreducible (F := E))
      (layerEquivV hV (a')) c := by rw [h1]; rfl
  rw [cutF_apply] at h2
  exact (coordBasis (C) (a').basis (unif_irreducible (F := E)) (layerEquivV hV (a'))).ne_zero c
    (h2.symm.trans hc)

end Coordinates

end Langlands.BushnellKutzko.SplitTypeJacquet
