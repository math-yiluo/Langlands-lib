import Langlands.BushnellKutzko.RelativeSplittingCoordinates

/-! # The layers of a lattice chain in a relative splitting basis

For a lattice chain `𝓛` normalized by `E` and an `E`-basis `w` splitting it, the classes of
the basis vectors of index `t` form a basis of the layer `L_t / L_{t+1}` over the residue
field of `E`, as soon as no other basis vector has index congruent to `t` modulo the period
of the chain over the integers of `E`.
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

/-- The residue of an integer of `E` acts on a class through the integer. -/
theorem residue_smul_intervalMk (x : 𝔬E) {t : ℤ} {v : V} (hv : v ∈ 𝓛.lattice t) :
    residue 𝔬E x • (𝓛.subfieldChain E hL).intervalMk t (t + 1) v hv =
      (𝓛.subfieldChain E hL).intervalMk t (t + 1) ((x : E) • v) (𝓛.subfieldInteger_smul_mem E hL t x hv) := by
  have h := algebraMap_smul kE x ((𝓛.subfieldChain E hL).intervalMk t (t + 1) v hv)
  rw [ResidueField.algebraMap_eq] at h
  rw [h]
  rfl

/-- The class of a finite sum is the sum of the classes. -/
theorem sum_intervalMk {κ : Type*} (s : Finset κ) (t : ℤ) (v : κ → V)
    (hv : ∀ k, v k ∈ 𝓛.lattice t) :
    ∑ k ∈ s, (𝓛.subfieldChain E hL).intervalMk t (t + 1) (v k) (hv k) =
      (𝓛.subfieldChain E hL).intervalMk t (t + 1) (∑ k ∈ s, v k) (Submodule.sum_mem _ fun k _ => hv k) := by
  have h1 : ∑ k ∈ s, (𝓛.subfieldChain E hL).intervalMk t (t + 1) (v k) (hv k) =
      ((𝓛.subfieldChain E hL).intervalSubmodule t (t + 1)).mkQ (∑ k ∈ s, (⟨v k, hv k⟩ : (𝓛.subfieldChain E hL).lattice t)) := by
    rw [map_sum]
    rfl
  rw [h1]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  simp

section Layer

variable {ι : Type*} [Fintype ι] (w : Module.Basis ι E V)

/-- The class in `L_t / L_{t+1}` of a basis vector of index `t`. -/
def layerVec (t : ℤ) (j : {j : ι // 𝓛.index hπ (w j) = t}) : (𝓛.subfieldChain E hL).Layer t :=
  (𝓛.subfieldChain E hL).intervalMk t (t + 1) (w j) ((𝓛.mem_iff_le_index hπ (w.ne_zero j) t).2 j.2.ge)

variable {w}

omit [Fintype ι] in
/-- A term `a • w j` of `L_t` lies in `L_{t+1}` when the index of `w j` is not congruent to
`t` modulo the period. -/
theorem smul_mem_succ {a : E} {j : ι} {t : ℤ}
    (hsep : (((𝓛.subfieldChain E hL).period : ℤ) ∣ 𝓛.index hπ (w j) - t) → 𝓛.index hπ (w j) = t)
    (hne : 𝓛.index hπ (w j) ≠ t) (h : a • w j ∈ 𝓛.lattice t) :
    a • w j ∈ 𝓛.lattice (t + 1) := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝔬E
  obtain ⟨n, u, -, hs⟩ := exists_factorization 𝓛 hL hϖ ha
  have h1 := (smul_mem_iff 𝓛 hL hπ ha (w.ne_zero j) t).mp h
  rw [smul_mem_iff 𝓛 hL hπ ha (w.ne_zero j)]
  have h2 : 𝓛.index hπ (w j) + StratumEquivalence.shift 𝓛 hL a ≠ t := by
    intro heq
    apply hne
    apply hsep
    refine ⟨-n, ?_⟩
    rw [hs] at heq
    linear_combination heq
  omega

variable (hw : Splits E 𝓛 w)

include hw in
/-- The classes of the basis vectors of index `t` are linearly independent in the layer. -/
theorem linearIndependent_layerVec (t : ℤ) :
    LinearIndependent kE (layerVec 𝓛 hL hπ w t) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j₀
  choose x hx using fun j => residue_surjective (R := 𝔬E) (g j)
  have hmem (j : {j : ι // 𝓛.index hπ (w j) = t}) : (w j : V) ∈ 𝓛.lattice t :=
    (𝓛.mem_iff_le_index hπ (w.ne_zero j) t).2 j.2.ge
  have hsum : ∑ j, g j • layerVec 𝓛 hL hπ w t j =
      (𝓛.subfieldChain E hL).intervalMk t (t + 1) (∑ j : {j : ι // 𝓛.index hπ (w j) = t}, (x j : E) • w j)
        (Submodule.sum_mem _ fun j _ => 𝓛.subfieldInteger_smul_mem E hL t (x j) (hmem j)) := by
    rw [← sum_intervalMk 𝓛 hL Finset.univ t (fun j => (x j : E) • w j)
      (fun j => 𝓛.subfieldInteger_smul_mem E hL t (x j) (hmem j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hx j]
    exact residue_smul_intervalMk 𝓛 hL (x j) (hmem j)
  rw [hsum, LatticeChain.intervalMk_eq_zero_iff] at hg
  let c : ι → E := fun j => if h : 𝓛.index hπ (w j) = t then ((x ⟨j, h⟩ : 𝔬E) : E) else 0
  have hc : ∑ j, c j • w j = ∑ j : {j : ι // 𝓛.index hπ (w j) = t}, (x j : E) • w j := by
    rw [← Finset.sum_filter_of_ne (p := fun j => 𝓛.index hπ (w j) = t)
      (fun j _ hj => by
        by_contra hne
        apply hj
        simp only [c, hne, ↓reduceDIte, zero_smul]),
      Finset.sum_subtype (p := fun j => 𝓛.index hπ (w j) = t)
        (Finset.univ.filter fun j => 𝓛.index hπ (w j) = t) (fun j => by simp) (fun j => c j • w j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, j.2, ↓reduceDIte]
  have hterm := hw (t + 1) c (hc ▸ hg) j₀
  simp only [c, j₀.2, ↓reduceDIte] at hterm
  rw [← hx j₀, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  by_cases h0 : ((x j₀ : 𝔬E) : E) = 0
  · have : x j₀ = 0 := Subtype.ext h0
    rw [this]
    exact not_isUnit_zero
  · apply not_isUnit_of_shift_pos 𝓛 hL
    have h1 := (smul_mem_iff 𝓛 hL hπ h0 (w.ne_zero j₀) (t + 1)).mp hterm
    have h2 := j₀.2
    omega

include hw in
/-- The classes of the basis vectors of index `t` span the layer, when no other basis vector
has index congruent to `t` modulo the period. -/
theorem span_layerVec (t : ℤ)
    (hsep : ∀ j, (((𝓛.subfieldChain E hL).period : ℤ) ∣ 𝓛.index hπ (w j) - t) → 𝓛.index hπ (w j) = t) :
    Submodule.span kE (Set.range (layerVec 𝓛 hL hπ w t)) = ⊤ := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝔬E
  rw [eq_top_iff]
  intro q _
  obtain ⟨v, hv, rfl⟩ := (𝓛.subfieldChain E hL).intervalMk_surjective t (t + 1) q
  have hmem (j : {j : ι // 𝓛.index hπ (w j) = t}) : (w j : V) ∈ 𝓛.lattice t :=
    (𝓛.mem_iff_le_index hπ (w.ne_zero j) t).2 j.2.ge
  have hint (j : {j : ι // 𝓛.index hπ (w j) = t}) :
      ∃ x : 𝔬E, (x : E) = w.repr v j := by
    apply exists_integer_of_shift_nonneg 𝓛 hL hϖ
    by_cases h0 : w.repr v j = 0
    · rw [h0]
      simp [StratumEquivalence.shift]
    · have h1 := (smul_mem_iff 𝓛 hL hπ h0 (w.ne_zero j) t).mp (repr_smul_mem 𝓛 hw hv j)
      have h2 := j.2
      omega
  choose x hx using hint
  have hsplit : v = ∑ j : {j : ι // 𝓛.index hπ (w j) = t}, (x j : E) • w j +
      ∑ j ∈ Finset.univ.filter (fun j => ¬ 𝓛.index hπ (w j) = t), w.repr v j • w j := by
    conv_lhs => rw [← w.sum_repr v]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => 𝓛.index hπ (w j) = t) (fun j => w.repr v j • w j),
      Finset.sum_subtype (p := fun j => 𝓛.index hπ (w j) = t)
        (Finset.univ.filter fun j => 𝓛.index hπ (w j) = t) (fun j => by simp) (fun j => w.repr v j • w j)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx j]
  have hrest : ∑ j ∈ Finset.univ.filter (fun j => ¬ 𝓛.index hπ (w j) = t),
      w.repr v j • w j ∈ 𝓛.lattice (t + 1) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [Finset.mem_filter] at hj
    exact smul_mem_succ 𝓛 hL hπ (hsep j) hj.2 (repr_smul_mem 𝓛 hw hv j)
  have hsum : (𝓛.subfieldChain E hL).intervalMk t (t + 1) v hv =
      ∑ j, residue 𝔬E (x j) • layerVec 𝓛 hL hπ w t j := by
    have h1 : ∑ j, residue 𝔬E (x j) • layerVec 𝓛 hL hπ w t j =
        (𝓛.subfieldChain E hL).intervalMk t (t + 1) (∑ j : {j : ι // 𝓛.index hπ (w j) = t}, (x j : E) • w j)
          (Submodule.sum_mem _ fun j _ =>
            𝓛.subfieldInteger_smul_mem E hL t (x j) (hmem j)) := by
      rw [← sum_intervalMk 𝓛 hL Finset.univ t (fun j => (x j : E) • w j)
        (fun j => 𝓛.subfieldInteger_smul_mem E hL t (x j) (hmem j))]
      exact Finset.sum_congr rfl fun j _ => residue_smul_intervalMk 𝓛 hL (x j) (hmem j)
    rw [h1, LatticeChain.intervalMk_eq_iff]
    have h2 : v - ∑ j : {j : ι // 𝓛.index hπ (w j) = t}, (x j : E) • w j =
        ∑ j ∈ Finset.univ.filter (fun j => ¬ 𝓛.index hπ (w j) = t), w.repr v j • w j := by
      conv_lhs => rw [hsplit]
      abel
    rw [h2]
    exact hrest
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- The basis of the layer `L_t / L_{t+1}` given by the classes of the basis vectors of index
`t`. -/
def layerBasis (t : ℤ)
    (hsep : ∀ j, (((𝓛.subfieldChain E hL).period : ℤ) ∣ 𝓛.index hπ (w j) - t) → 𝓛.index hπ (w j) = t) :
    Module.Basis {j : ι // 𝓛.index hπ (w j) = t} kE ((𝓛.subfieldChain E hL).Layer t) :=
  Module.Basis.mk (linearIndependent_layerVec 𝓛 hL hπ hw t)
    (span_layerVec 𝓛 hL hπ hw t hsep).ge

@[simp] theorem layerBasis_apply (t : ℤ)
    (hsep : ∀ j, (((𝓛.subfieldChain E hL).period : ℤ) ∣ 𝓛.index hπ (w j) - t) → 𝓛.index hπ (w j) = t)
    (j : {j : ι // 𝓛.index hπ (w j) = t}) :
    layerBasis 𝓛 hL hπ hw t hsep j = layerVec 𝓛 hL hπ w t j := by
  simp [layerBasis]

end Layer

end Langlands.BushnellKutzko.RelativeSplitting
