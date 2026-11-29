import Langlands.BushnellKutzko.AdjointLatticeBounds
import Langlands.BushnellKutzko.RadicalFiltrationProof
import Langlands.BushnellKutzko.TraceDualIndex

/-! # Full integral submodules and uniform commensurability -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uK uW uV

section Full

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {W : Type uW} [AddCommGroup W] [Module K W]

/-- An integral submodule is full when every vector has a nonzero integral multiple in it. -/
def IsFullSubmodule (P : Submodule 𝒪[K] W) : Prop :=
  ∀ x : W, ∃ a : 𝒪[K], a ≠ 0 ∧ a • x ∈ P

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem IsFullSubmodule.mono {P Q : Submodule 𝒪[K] W} (hP : IsFullSubmodule P) (h : P ≤ Q) :
    IsFullSubmodule Q := fun x =>
  let ⟨a, ha, hax⟩ := hP x
  ⟨a, ha, h hax⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem IsFullSubmodule.inf {P Q : Submodule 𝒪[K] W} (hP : IsFullSubmodule P)
    (hQ : IsFullSubmodule Q) : IsFullSubmodule (P ⊓ Q) := fun x => by
  obtain ⟨a, ha, hax⟩ := hP x
  obtain ⟨b, hb, hbx⟩ := hQ x
  refine ⟨a * b, mul_ne_zero ha hb, ?_, ?_⟩
  · rw [mul_comm, mul_smul]
    exact P.smul_mem b hax
  · rw [mul_smul]
    exact Q.smul_mem a hbx

/-- A power of the maximal ideal moves a finitely generated submodule into a full one. -/
theorem IsFullSubmodule.exists_pow_smul_le {P M : Submodule 𝒪[K] W} (hP : IsFullSubmodule P)
    (hM : M.FG) : ∃ N : ℕ, 𝓂[K] ^ N • M ≤ P := by
  classical
  obtain ⟨s, rfl⟩ := hM
  choose f hf using hP
  let a : 𝒪[K] := ∏ x ∈ s, f x
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (hf x).1
  have hgen : ∀ x ∈ s, a • x ∈ P := by
    intro x hx
    have he : a = (∏ y ∈ s.erase x, f y) * f x := (Finset.prod_erase_mul s f hx).symm
    rw [he, mul_smul]
    exact P.smul_mem _ (hf x).2
  have hspan : ∀ m ∈ Submodule.span 𝒪[K] (s : Set W), a • m ∈ P := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact P.add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact P.smul_mem c hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨N, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  refine ⟨N, ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Submodule.smul_le]
  intro r hr m hm
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have hpow : ϖ ^ N = (↑u⁻¹ : 𝒪[K]) * a := by
    rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [mul_smul, hpow, mul_smul]
  exact P.smul_mem _ (P.smul_mem _ (hspan m hm))

/-- Two finitely generated full submodules are uniformly commensurable. -/
theorem IsFullSubmodule.exists_pow_smul_le_inf {P₁ P₂ : Submodule 𝒪[K] W}
    (h₁ : IsFullSubmodule P₁) (h₂ : IsFullSubmodule P₂) (f₁ : P₁.FG) (f₂ : P₂.FG) :
    ∃ N : ℕ, 𝓂[K] ^ N • P₁ ≤ P₁ ⊓ P₂ ∧ 𝓂[K] ^ N • P₂ ≤ P₁ ⊓ P₂ := by
  obtain ⟨N₁, hN₁⟩ := (h₁.inf h₂).exists_pow_smul_le f₁
  obtain ⟨N₂, hN₂⟩ := (h₁.inf h₂).exists_pow_smul_le f₂
  refine ⟨max N₁ N₂, ?_, ?_⟩
  · exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left _ _))).trans hN₁
  · exact (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right _ _))).trans hN₂

end Full

section Chains

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type uV} [AddCommGroup V] [Module K V]

/-- Every step of the endomorphism filtration of a lattice chain is full. -/
theorem LatticeChain.isFullSubmodule_endFiltration (L : LatticeChain 𝒪[K] K V) (n : ℤ) :
    IsFullSubmodule (L.endFiltration n) := by
  intro x
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨t, ht⟩ := L.exists_uniformizer_pow_mem_endFiltration hϖ x n
  refine ⟨ϖ ^ t, pow_ne_zero _ hϖ.ne_zero, ?_⟩
  have : (ϖ ^ t : 𝒪[K]) • x = ((ϖ : K) ^ t) • x := by
    change ((ϖ ^ t : 𝒪[K]) : K) • x = _
    push_cast
    rfl
  rw [this]
  exact ht

/-- Powers of the maximal ideal shift the radical filtration by multiples of the period. -/
theorem LatticeChain.pow_smul_endFiltration (L : LatticeChain 𝒪[K] K V) (n : ℤ) (k : ℕ) :
    𝓂[K] ^ k • L.endFiltration n = L.endFiltration (n + k * L.period) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Submodule.mul_smul, ih, hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
      ← L.endFiltration_add_period_eq_smul hϖ]
    congr 1
    push_cast
    ring

/-- Some step of the radical filtration lies in any full integral submodule. -/
theorem LatticeChain.exists_endFiltration_le_of_isFull (L : LatticeChain 𝒪[K] K V)
    {X : Submodule 𝒪[K] (Module.End K V)} (hX : IsFullSubmodule X) :
    ∃ m : ℕ, 1 ≤ m ∧ L.endFiltration m ≤ X := by
  obtain ⟨N, hN⟩ := hX.exists_pow_smul_le (L.fg_endFiltration 0)
  rw [L.pow_smul_endFiltration] at hN
  refine ⟨N * L.period + 1, by omega, le_trans (L.endFiltration_antitone ?_) hN⟩
  push_cast
  omega

end Chains

section Indices

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {V : Type uV} [AddCommGroup V] [Module K V]

/-- Two finitely generated full submodules of the endomorphism algebra are commensurable. -/
theorem relIndex_ne_zero_of_isFull {P₁ P₂ : Submodule 𝒪[K] (Module.End K V)}
    (h₁ : IsFullSubmodule P₁) (h₂ : IsFullSubmodule P₂) (f₁ : P₁.FG) :
    P₂.toAddSubgroup.relIndex P₁.toAddSubgroup ≠ 0 := by
  obtain ⟨N, hN⟩ := (h₁.inf h₂).exists_pow_smul_le f₁
  have h := relIndex_ne_zero_of_pow_smul_le f₁ hN
  have he : (P₁ ⊓ P₂).toAddSubgroup = P₁.toAddSubgroup ⊓ P₂.toAddSubgroup :=
    AddSubgroup.ext fun _ => Iff.rfl
  rwa [he, AddSubgroup.inf_relIndex_left] at h

/-- For two lattice chains, duality gives `(𝔄₂ : 𝔄₁) = (𝔓₁ : 𝔓₂)` for the orders and their
radicals, and the radicals are commensurable. -/
theorem LatticeChain.indexRatio_order_radical (C₁ C₂ : LatticeChain 𝒪[K] K V) :
    indexRatio (C₂.endFiltration 0).toAddSubgroup (C₁.endFiltration 0).toAddSubgroup =
      indexRatio (C₁.endFiltration 1).toAddSubgroup (C₂.endFiltration 1).toAddSubgroup ∧
    (C₂.endFiltration 1).toAddSubgroup.relIndex (C₁.endFiltration 1).toAddSubgroup ≠ 0 ∧
    (C₁.endFiltration 1).toAddSubgroup.relIndex (C₂.endFiltration 1).toAddSubgroup ≠ 0 := by
  have := C₁.finiteDimensional
  have hd₁ := traceLatticeDual_endFiltration C₁ 1
  have hd₂ := traceLatticeDual_endFiltration C₂ 1
  rw [sub_self] at hd₁ hd₂
  obtain ⟨N, hN₁, hN₂⟩ := (C₁.isFullSubmodule_endFiltration 1).exists_pow_smul_le_inf
    (C₂.isFullSubmodule_endFiltration 1) (C₁.fg_endFiltration 1) (C₂.fg_endFiltration 1)
  have hEd := indexRatio_traceLatticeDual (C₁.fg_endFiltration 1) (C₂.fg_endFiltration 1)
    (by rw [hd₁]; exact C₁.fg_endFiltration 0) (by rw [hd₂]; exact C₂.fg_endFiltration 0) hN₁ hN₂
  rw [hd₁, hd₂] at hEd
  exact ⟨hEd.symm, relIndex_ne_zero_of_isFull (C₁.isFullSubmodule_endFiltration 1)
      (C₂.isFullSubmodule_endFiltration 1) (C₁.fg_endFiltration 1),
    relIndex_ne_zero_of_isFull (C₂.isFullSubmodule_endFiltration 1)
      (C₁.isFullSubmodule_endFiltration 1) (C₂.fg_endFiltration 1)⟩

end Indices

end Langlands.BushnellKutzko
