import Langlands.BushnellKutzko.LatticeChainPeriodInsertion
import Langlands.BushnellKutzko.LevelZeroSplitType
import Langlands.Group.GL.Blocks

/-! # Refining a lattice chain along the first block of a layer -/

open IsLocalRing

noncomputable section

namespace Langlands

namespace GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n)

/-- A standard coordinate lies in the first block exactly when its block is the first one. -/
theorem index_val_lt_size_zero_iff (h0 : 0 < B.length) (i : Fin B.length) (a : Fin (B.size i)) :
    (B.index i a).val < B.size ⟨0, h0⟩ ↔ i.val = 0 := by
  have hval : (B.index i a).val =
      ∑ l : Fin i.val, B.size (Fin.castLE i.isLt.le l) + a.val := by
    simp only [index, indexEquiv, Function.Embedding.coeFn_mk, Equiv.trans_apply,
      finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  rw [hval]
  constructor
  · intro h
    by_contra hi
    have hle : B.size ⟨0, h0⟩ ≤ ∑ l : Fin i.val, B.size (Fin.castLE i.isLt.le l) :=
      Finset.single_le_sum (f := fun l : Fin i.val => B.size (Fin.castLE i.isLt.le l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin i.val))
    omega
  · intro hi
    obtain rfl : i = ⟨0, h0⟩ := Fin.ext hi
    simp

/-- A proper standard parabolic has at least two blocks. -/
theorem one_lt_length_of_parabolic_ne_top (R : Type*) [CommRing R] (h : B.parabolic R ≠ ⊤) :
    1 < B.length := by
  by_contra hl
  apply h
  rw [eq_top_iff]
  intro g _
  rw [mem_parabolic_iff]
  intro i j a b hji
  have : j.val < i.val := hji
  omega

/-- When there are at least two blocks, the first block is a proper part of the rank. -/
theorem size_zero_lt (h1 : 1 < B.length) : B.size ⟨0, by omega⟩ < n := by
  have h := Finset.add_le_sum (f := B.size) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (⟨0, by omega⟩ : Fin B.length)) (Finset.mem_univ (⟨1, h1⟩ : Fin B.length))
    (by simp [Fin.ext_iff])
  have := B.positive ⟨1, h1⟩
  rw [B.sum_eq] at h
  omega

variable (R : Type*) [CommRing R]

/-- A matrix which differs from the identity only in entries whose row lies in the first block
and whose column lies outside it belongs to the block unipotent radical. -/
theorem mem_unipotentSubgroup_of_head (h0 : 0 < B.length) (g : GeneralLinear n R)
    (hg : ∀ r s, (g : Matrix (Fin n) (Fin n) R) r s ≠ (1 : Matrix (Fin n) (Fin n) R) r s →
      r.val < B.size ⟨0, h0⟩ ∧ B.size ⟨0, h0⟩ ≤ s.val) :
    g ∈ B.unipotentSubgroup R := by
  classical
  rw [mem_unipotentSubgroup_iff, mem_parabolic_iff]
  refine ⟨fun i j a b hji => ?_, fun i a b => ?_⟩
  · have hij : B.index i a ≠ B.index j b := fun heq => by
      have := congrArg Sigma.fst (B.indexEquiv.injective heq)
      exact (ne_of_gt hji) this
    by_contra hne
    obtain ⟨h1, -⟩ := hg _ _ (by rwa [Matrix.one_apply_ne hij])
    have : j.val < i.val := hji
    rw [B.index_val_lt_size_zero_iff h0] at h1
    omega
  · have hone : (1 : Matrix (Fin n) (Fin n) R) (B.index i a) (B.index i b) =
        if a = b then 1 else 0 := by
      simp only [Matrix.one_apply, (B.index i).injective.eq_iff]
    by_contra hne
    obtain ⟨h1, h2⟩ := hg _ _ (by rwa [hone])
    rw [B.index_val_lt_size_zero_iff h0] at h1
    have h2' := (B.index_val_lt_size_zero_iff h0 i b).mpr h1
    omega

end GeneralLinear.BlockShape

namespace BushnellKutzko.LatticeChain

universe uO uK uV

variable {O : Type uO} {K : Type uK} {V : Type uV} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] (L : LatticeChain O K V)

/-- The preimage in `L_i` of a submodule `W` of the layer `L_i / L_{i+1}`. -/
def layerPreimage (i : ℤ) (W : Submodule O (L.Layer i)) : Submodule O V :=
  (W.comap (L.intervalSubmodule i (i + 1)).mkQ).map (L.lattice i).subtype

variable {L} in
theorem mem_layerPreimage {i : ℤ} {W : Submodule O (L.Layer i)} {v : V} :
    v ∈ L.layerPreimage i W ↔ ∃ hv : v ∈ L.lattice i, L.intervalMk i (i + 1) v hv ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨hv, hw⟩
    exact ⟨⟨v, hv⟩, hw, rfl⟩

theorem layerPreimage_le (i : ℤ) (W : Submodule O (L.Layer i)) :
    L.layerPreimage i W ≤ L.lattice i :=
  fun _ hv => (mem_layerPreimage.mp hv).1

theorem lattice_succ_le_layerPreimage (i : ℤ) (W : Submodule O (L.Layer i)) :
    L.lattice (i + 1) ≤ L.layerPreimage i W := fun v hv =>
  mem_layerPreimage.mpr ⟨L.antitone (by omega) hv, by
    rw [(L.intervalMk_eq_zero_iff _).mpr hv]
    exact zero_mem W⟩

theorem lattice_succ_lt_layerPreimage {i : ℤ} {W : Submodule O (L.Layer i)} (hW : W ≠ ⊥) :
    L.lattice (i + 1) < L.layerPreimage i W := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨v, hv, rfl⟩ := L.intervalMk_surjective i (i + 1) w
  refine lt_of_le_of_ne (L.lattice_succ_le_layerPreimage i W) fun h => hw0 ?_
  rw [L.intervalMk_eq_zero_iff, h]
  exact mem_layerPreimage.mpr ⟨hv, hw⟩

theorem layerPreimage_lt {i : ℤ} {W : Submodule O (L.Layer i)} (hW : W ≠ ⊤) :
    L.layerPreimage i W < L.lattice i := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ W := by
    by_contra h
    push Not at h
    exact hW (eq_top_iff.mpr fun w _ => h w)
  obtain ⟨v, hv, rfl⟩ := L.intervalMk_surjective i (i + 1) w
  refine lt_of_le_of_ne (L.layerPreimage_le i W) fun h => hw ?_
  have hv' : v ∈ L.layerPreimage i W := by rw [h]; exact hv
  obtain ⟨_, hw'⟩ := mem_layerPreimage.mp hv'
  exact hw'

section Residue

variable [IsLocalRing O]

/-- The span of the first `m` vectors of a residue-field basis of a layer. -/
def headSpan {i : ℤ} {d : ℕ} (c : Module.Basis (Fin d) (ResidueField O) (L.Layer i)) (m : ℕ) :
    Submodule (ResidueField O) (L.Layer i) :=
  Submodule.span (ResidueField O) (c '' {r | r.val < m})

variable {L}

theorem repr_eq_zero_of_mem_headSpan {i : ℤ} {d : ℕ}
    {c : Module.Basis (Fin d) (ResidueField O) (L.Layer i)} {m : ℕ} {w : L.Layer i}
    (hw : w ∈ L.headSpan c m) {r : Fin d} (hr : m ≤ r.val) : c.repr w r = 0 := by
  rw [headSpan, Module.Basis.mem_span_image] at hw
  by_contra h
  have := hw (Finsupp.mem_support_iff.mpr h)
  simp only [Set.mem_ofPred_eq] at this
  omega

theorem basis_mem_headSpan {i : ℤ} {d : ℕ} (c : Module.Basis (Fin d) (ResidueField O) (L.Layer i))
    {m : ℕ} {r : Fin d} (hr : r.val < m) : c r ∈ L.headSpan c m :=
  Submodule.subset_span ⟨r, hr, rfl⟩

theorem headSpan_ne_bot {i : ℤ} {d : ℕ} (c : Module.Basis (Fin d) (ResidueField O) (L.Layer i))
    {m : ℕ} (hm : 0 < m) (hd : 0 < d) : L.headSpan c m ≠ ⊥ := by
  intro h
  have := L.basis_mem_headSpan c (r := ⟨0, hd⟩) hm
  rw [h, Submodule.mem_bot] at this
  exact c.ne_zero _ this

theorem headSpan_ne_top {i : ℤ} {d : ℕ} (c : Module.Basis (Fin d) (ResidueField O) (L.Layer i))
    {m : ℕ} (hm : m < d) : L.headSpan c m ≠ ⊤ := by
  intro h
  have h1 := repr_eq_zero_of_mem_headSpan (h ▸ Submodule.mem_top : c ⟨m, hm⟩ ∈ L.headSpan c m)
    (r := ⟨m, hm⟩) le_rfl
  simp at h1

variable (L)

/-- The difference between an entry of the layer reduction of `g` and the corresponding entry of
the identity matrix is a coordinate of the image of a lift of a basis vector under `g - 1`. -/
theorem layerReduction_sub_one_apply {d : Fin L.period → ℕ}
    (c : ∀ i, Module.Basis (Fin (d i)) (ResidueField O) (L.Layer (i : ℕ)))
    (g : L.unitFiltration 0) (i : Fin L.period) (r s : Fin (d i)) (v : V)
    (hv : v ∈ L.lattice (i : ℕ)) (hvs : L.intervalMk (i : ℕ) ((i : ℕ) + 1 : ℤ) v hv = c i s)
    (hgv : ((g.1 : Module.End K V) - 1) v ∈ L.lattice (i : ℕ)) :
    (L.layerReduction c g i : Matrix (Fin (d i)) (Fin (d i)) (ResidueField O)) r s -
        (1 : Matrix (Fin (d i)) (Fin (d i)) (ResidueField O)) r s =
      (c i).repr
        (L.intervalMk (i : ℕ) ((i : ℕ) + 1 : ℤ) (((g.1 : Module.End K V) - 1) v) hgv) r := by
  have hspec := L.layerReduction_spec c g i v hv
  have hsub : L.intervalMk (i : ℕ) ((i : ℕ) + 1 : ℤ) (((g.1 : Module.End K V) - 1) v) hgv =
      L.intervalMk (i : ℕ) ((i : ℕ) + 1 : ℤ) ((g.1 : Module.End K V) v)
          (L.mem_order.mp g.2.1 _ _ hv) - L.intervalMk (i : ℕ) ((i : ℕ) + 1 : ℤ) v hv := by
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _ - Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_sub]
    congr 1
  rw [hsub, ← hspec, hvs, map_sub, Matrix.GeneralLinearGroup.toLin'_apply,
    Fintype.linearCombination_apply]
  simp [map_sum, Finsupp.single_eq_pi_single, Matrix.one_apply, Pi.single_apply]

/-- If `g - 1` maps `L_i` into `L_{i+1}`, then `g` acts trivially on the `i`-th layer. -/
theorem layerReduction_eq_one {d : Fin L.period → ℕ}
    (c : ∀ i, Module.Basis (Fin (d i)) (ResidueField O) (L.Layer (i : ℕ)))
    (g : L.unitFiltration 0) (i : Fin L.period)
    (hg : ∀ v ∈ L.lattice (i : ℕ),
      ((g.1 : Module.End K V) - 1) v ∈ L.lattice ((i : ℕ) + 1 : ℤ)) :
    L.layerReduction c g i = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun r s => ?_
  obtain ⟨v, hv, hvs⟩ := L.intervalMk_surjective (i : ℕ) ((i : ℕ) + 1 : ℤ) (c i s)
  have hgv : ((g.1 : Module.End K V) - 1) v ∈ L.lattice (i : ℕ) :=
    L.antitone (by omega) (hg v hv)
  have h := L.layerReduction_sub_one_apply c g i r s v hv hvs hgv
  rw [(L.intervalMk_eq_zero_iff hgv).mpr (hg v hv), map_zero, Finsupp.coe_zero, Pi.zero_apply,
    sub_eq_zero] at h
  rw [Matrix.GeneralLinearGroup.coe_one]
  exact h

/-- Let `P` be the preimage in `L_i` of the span of the first `k` basis vectors of the `i`-th
layer, where `k` is the size of the first block of `B`. If `g - 1` maps `L_i` into `P` and `P`
into `L_{i+1}`, then the reduction of `g` on the `i`-th layer lies in the unipotent radical of
the standard parabolic of `B`. -/
theorem layerReduction_mem_unipotentSubgroup {d : Fin L.period → ℕ}
    (c : ∀ i, Module.Basis (Fin (d i)) (ResidueField O) (L.Layer (i : ℕ)))
    (g : L.unitFiltration 0) (i : Fin L.period) (B : GeneralLinear.BlockShape (d i))
    (h0 : 0 < B.length)
    (h1 : ∀ v ∈ L.lattice (i : ℕ), ((g.1 : Module.End K V) - 1) v ∈
      L.layerPreimage (i : ℕ) ((L.headSpan (c i) (B.size ⟨0, h0⟩)).restrictScalars O))
    (h2 : ∀ v ∈ L.layerPreimage (i : ℕ) ((L.headSpan (c i) (B.size ⟨0, h0⟩)).restrictScalars O),
      ((g.1 : Module.End K V) - 1) v ∈ L.lattice ((i : ℕ) + 1 : ℤ)) :
    L.layerReduction c g i ∈ B.unipotentSubgroup (ResidueField O) := by
  refine B.mem_unipotentSubgroup_of_head _ h0 _ fun r s hrs => ?_
  obtain ⟨v, hv, hvs⟩ := L.intervalMk_surjective (i : ℕ) ((i : ℕ) + 1 : ℤ) (c i s)
  have hP := h1 v hv
  have hgv : ((g.1 : Module.End K V) - 1) v ∈ L.lattice (i : ℕ) := L.layerPreimage_le _ _ hP
  have h := L.layerReduction_sub_one_apply c g i r s v hv hvs hgv
  rw [← sub_ne_zero, h] at hrs
  constructor
  · by_contra hr
    obtain ⟨_, hw⟩ := mem_layerPreimage.mp hP
    exact hrs (repr_eq_zero_of_mem_headSpan ((Submodule.restrictScalars_mem _ _ _).mp hw)
      (by omega))
  · by_contra hs
    have hvP : v ∈ L.layerPreimage (i : ℕ)
        ((L.headSpan (c i) (B.size ⟨0, h0⟩)).restrictScalars O) := by
      refine mem_layerPreimage.mpr ⟨hv, ?_⟩
      rw [hvs]
      exact (Submodule.restrictScalars_mem _ _ _).mpr (L.basis_mem_headSpan (c i) (by omega))
    apply hrs
    rw [(L.intervalMk_eq_zero_iff hgv).mpr (h2 v hvP), map_zero, Finsupp.coe_zero, Pi.zero_apply]

end Residue

section Refine

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- **Refinement at a noncuspidal layer.** Given residue-field bases `c` of the layers of `L`, a
layer `i₀` and a block shape `B` of its rank with at least two blocks (which holds when its
standard parabolic is proper, see `exists_refinement_layerReduction_of_parabolic_ne_top`), there
is a lattice
chain `M` of period one more than `L`, with the same zeroth lattice and containing every lattice
of `L`, such that every `g ∈ U(𝔄(L))` with `g - 1` of depth one for `M` acts trivially on every
layer other than the `i₀`-th, and on the `i₀`-th layer by an element of the unipotent radical of
the standard parabolic of `B`. -/
theorem exists_refinement_layerReduction {d : Fin L.period → ℕ}
    (c : ∀ i, Module.Basis (Fin (d i)) (ResidueField O) (L.Layer (i : ℕ))) (i0 : Fin L.period)
    (B : GeneralLinear.BlockShape (d i0)) (hl : 1 < B.length) :
    ∃ M : LatticeChain O K V, M.period = L.period + 1 ∧ M.lattice 0 = L.lattice 0 ∧
      (∀ i, ∃ j, M.lattice j = L.lattice i) ∧
      ∀ g : L.unitFiltration 0, (g.1 : Module.End K V) - 1 ∈ M.endFiltration 1 →
        (∀ i, i ≠ i0 → L.layerReduction c g i = 1) ∧
        L.layerReduction c g i0 ∈ B.unipotentSubgroup (ResidueField O) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have h0 : 0 < B.length := by omega
  have hk := B.size_zero_lt hl
  have hkpos := B.positive ⟨0, h0⟩
  have hW0 : (L.headSpan (c i0) (B.size ⟨0, h0⟩)).restrictScalars O ≠ ⊥ := by
    rw [Ne, Submodule.restrictScalars_eq_bot_iff]
    exact L.headSpan_ne_bot (c i0) hkpos (by omega)
  have hWt : (L.headSpan (c i0) (B.size ⟨0, h0⟩)).restrictScalars O ≠ ⊤ := by
    rw [Ne, Submodule.restrictScalars_eq_top_iff]
    exact L.headSpan_ne_top (c i0) hk
  have hi0 : (0 : ℤ) ≤ ((i0 : ℕ) : ℤ) := by positivity
  have hd : ((i0 : ℕ) : ℤ) < L.period := by exact_mod_cast i0.isLt
  have h1 := L.lattice_succ_lt_layerPreimage hW0
  have h2 := L.layerPreimage_lt hWt
  refine ⟨L.insertChain hπ hi0 hd h1 h2, L.period_insertChain hπ hi0 hd h1 h2,
    L.insertChain_lattice_zero hπ hi0 hd h1 h2, L.exists_insertChain_lattice_eq hπ hi0 hd h1 h2,
    fun g hg => ?_⟩
  obtain ⟨hA, hB1, hB2⟩ := L.mapsTo_of_mem_insertChain_endFiltration hπ hi0 hd h1 h2 hg
  refine ⟨fun i hi => L.layerReduction_eq_one c g i fun v hv => hA _ (by positivity)
    (by exact_mod_cast i.isLt) (fun h => hi (Fin.ext (by exact_mod_cast h))) v hv,
    L.layerReduction_mem_unipotentSubgroup c g i0 B h0 hB1 hB2⟩

/-- The form of `exists_refinement_layerReduction` with a proper standard parabolic. -/
theorem exists_refinement_layerReduction_of_parabolic_ne_top {d : Fin L.period → ℕ}
    (c : ∀ i, Module.Basis (Fin (d i)) (ResidueField O) (L.Layer (i : ℕ))) (i0 : Fin L.period)
    (B : GeneralLinear.BlockShape (d i0)) (hB : B.parabolic (ResidueField O) ≠ ⊤) :
    ∃ M : LatticeChain O K V, M.period = L.period + 1 ∧ M.lattice 0 = L.lattice 0 ∧
      (∀ i, ∃ j, M.lattice j = L.lattice i) ∧
      ∀ g : L.unitFiltration 0, (g.1 : Module.End K V) - 1 ∈ M.endFiltration 1 →
        (∀ i, i ≠ i0 → L.layerReduction c g i = 1) ∧
        L.layerReduction c g i0 ∈ B.unipotentSubgroup (ResidueField O) :=
  L.exists_refinement_layerReduction c i0 B (B.one_lt_length_of_parabolic_ne_top _ hB)

end Refine

end BushnellKutzko.LatticeChain

end Langlands
