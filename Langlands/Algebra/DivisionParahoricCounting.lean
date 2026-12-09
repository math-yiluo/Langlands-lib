import Langlands.Algebra.DivisionParahoricCosets
import Langlands.Algebra.DivisionParahoric
import Langlands.HarmonicAnalysis.UnitConjugation.DegreeWindowUnfolding

/-! # Measures of the sets of conjugators into a parahoric order -/

noncomputable section

open Matrix MeasureTheory Set
open scoped Pointwise

namespace Langlands.CentralDivision

universe u

section Generic

variable {G α : Type*}

/-- A locally constant map takes finitely many values on a compact set. -/
theorem finite_image_of_isLocallyConstant [TopologicalSpace G] {f : G → α}
    (hf : IsLocallyConstant f) {X : Set G} (hX : IsCompact X) : (f '' X).Finite := by
  let : TopologicalSpace α := ⊥
  have : DiscreteTopology α := ⟨rfl⟩
  exact (hX.image hf.continuous).finite_of_discrete

theorem preimage_smul_set_mulEquiv [Group G] {G' : Type*} [Group G'] (φ : G ≃* G') (a : G')
    (S : Set G') : φ ⁻¹' (a • S) = φ.symm a • φ ⁻¹' S := by
  ext g
  rw [mem_preimage, mem_smul_set_iff_inv_smul_mem, mem_smul_set_iff_inv_smul_mem, mem_preimage,
    smul_eq_mul, smul_eq_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]

variable [Group G] [TopologicalSpace G]

/-- A map invariant under right multiplication by an open set containing `1` is locally
constant. -/
theorem isLocallyConstant_of_mul_right_invariant [ContinuousMul G] {f : G → α} {U : Set G}
    (hU : IsOpen U) (h1 : (1 : G) ∈ U) (hf : ∀ g, ∀ p ∈ U, f (g * p) = f g) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨x • U, hU.smul x, ⟨1, h1, by simp⟩, ?_⟩
  rintro y ⟨p, hp, rfl⟩
  exact hf x p hp

end Generic

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ} {Y : Matrix (Fin m) (Fin m) D}

theorem latticeChainOf_mul_of_mem (t : Finset ℤ) (g p : (Matrix (Fin m) (Fin m) D)ˣ)
    (hp : p ∈ parahoricUnits K D m t) :
    latticeChainOf K D m t (g * p) = latticeChainOf K D m t g := by
  classical
  rw [latticeChainOf, latticeChainOf]
  refine Finset.image_congr fun s hs => ?_
  rw [Units.val_mul, latMap_mul, (mem_parahoricUnits.mp hp) s hs]

variable [TopologicalSpace D] [IsModuleTopology K D]
  {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

variable (K D) in
theorem isLocallyConstant_latticeChainOf_comp (t : Finset ℤ) (φ : G ≃* (Matrix (Fin m) (Fin m) D)ˣ)
    (hφ : Continuous φ) : IsLocallyConstant fun g => latticeChainOf K D m t (φ g) :=
  isLocallyConstant_of_mul_right_invariant ((isOpen_parahoricUnits t).preimage hφ)
    (by simp [mem_preimage, map_one])
    fun g p hp => by rw [map_mul, latticeChainOf_mul_of_mem t _ _ hp]

variable (K D) in
theorem isLocallyConstant_matDeg_comp (hm : 0 < m) (φ : G ≃* (Matrix (Fin m) (Fin m) D)ˣ)
    (hφ : Continuous φ) : IsLocallyConstant fun g => matDeg K D m (φ g) :=
  isLocallyConstant_of_mul_right_invariant
    ((isOpen_parahoricUnits (K := K) (D := D) (m := m) {0}).preimage hφ)
    (by simp [mem_preimage, map_one])
    fun g p hp => by
      rw [map_mul, matDeg_mul hm,
        matDeg_eq_zero_of_mem_parahoricUnits hm (Finset.singleton_nonempty 0) hp, add_zero]

/-- For `m > 0` and a nonempty type `t`, the cyclic chains of stable lattices of type `t` and
degree `j` are finite in number when the set of conjugators `g` of degree `j` with
`g⁻¹ Y g ∈ 𝔄_t` is compact. -/
theorem finite_stableChains (hm : 0 < m) {t : Finset ℤ} (htne : t.Nonempty)
    (φ : G ≃* (Matrix (Fin m) (Fin m) D)ˣ) (hφ : Continuous φ) {j : ℤ}
    (hX : IsCompact {g : G | (((φ g)⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) :
      Matrix (Fin m) (Fin m) D) * Y * (φ g : Matrix (Fin m) (Fin m) D) ∈
        parahoricOrder K D m t ∧ matDeg K D m (φ g) = j}) :
    (stableChains K D m Y j t).Finite := by
  refine (finite_image_of_isLocallyConstant (isLocallyConstant_latticeChainOf_comp K D t φ hφ)
    hX).subset ?_
  intro 𝓛 h𝓛
  obtain ⟨g, hg, hdeg, hchain⟩ := exists_latticeChainOf_eq hm htne h𝓛
  exact ⟨φ.symm g, ⟨by simpa using hg, by simpa using hdeg⟩, by simpa using hchain⟩

omit [ContinuousMul G] in
/-- For `m > 0`, a nonempty type `t ⊆ [0, m)`, a left-invariant measure `μ` on `G`, and a
finite set `stableChains K D m Y j t`, the set of conjugators `g` of degree `j` with
`g⁻¹ Y g ∈ 𝔄_t` has measure `N · μ(φ⁻¹(P_t))`, where `N` is the number of cyclic chains of
`Y`-stable lattices of type `t` and degree `j`. The finiteness hypothesis holds when that set of
conjugators is compact (`finite_stableChains`). -/
theorem measure_setOf_conj_mem_parahoricOrder [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (hm : 0 < m) {t : Finset ℤ}
    (ht : t ⊆ Finset.Ico 0 (m : ℤ)) (htne : t.Nonempty) (φ : G ≃* (Matrix (Fin m) (Fin m) D)ˣ)
    (hφ : Continuous φ) {j : ℤ} (hfin : (stableChains K D m Y j t).Finite) :
    μ {g : G | (((φ g)⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) :
      Matrix (Fin m) (Fin m) D) * Y * (φ g : Matrix (Fin m) (Fin m) D) ∈
        parahoricOrder K D m t ∧ matDeg K D m (φ g) = j} =
      (stableChains K D m Y j t).ncard * μ (φ ⁻¹' (parahoricUnits K D m t : Set _)) := by
  refine HarmonicAnalysis.UnitConjugation.measure_eq_ncard_mul_of_fibres μ ((isOpen_parahoricUnits t).preimage hφ).measurableSet
    (fun g => latticeChainOf K D m t (φ g)) hfin ?_ ?_
  · rintro g ⟨hg, hdeg⟩
    rw [mem_preimage, ← hdeg]
    exact latticeChainOf_mem_stableChains hm ht (by simpa using hg)
  · intro 𝓛 h𝓛
    obtain ⟨g₀, hg₀⟩ := setOf_latticeChainOf_eq (Y := Y) hm htne h𝓛
    refine ⟨φ.symm g₀, ?_⟩
    rw [← preimage_smul_set_mulEquiv, ← hg₀]
    ext g
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, and_assoc]

/-- For `m > 0`, the `Y`-stable lattices with index in `[a, b]` are finite in number when the set
of conjugators `g` with `g⁻¹ Y g ∈ 𝔄_{0}` and degree in `[a, b]` is compact. -/
theorem finite_setOf_stableLattice (hm : 0 < m) (φ : G ≃* (Matrix (Fin m) (Fin m) D)ˣ)
    (hφ : Continuous φ) {a b : ℤ}
    (hX : IsCompact {g : G | (((φ g)⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) :
      Matrix (Fin m) (Fin m) D) * Y * (φ g : Matrix (Fin m) (Fin m) D) ∈
        parahoricOrder K D m {0} ∧ matDeg K D m (φ g) ∈ Icc a b}) :
    {L | IsLattice K D m L ∧ latMap m Y L ≤ L ∧ a ≤ latIdx K D m L ∧
      latIdx K D m L ≤ b}.Finite := by
  have hlc : IsLocallyConstant fun g =>
      latMap m (φ g : Matrix (Fin m) (Fin m) D) (stdLattice K D m 0) :=
    isLocallyConstant_of_mul_right_invariant
      ((isOpen_parahoricUnits (K := K) (D := D) (m := m) {0}).preimage hφ)
      (by simp [mem_preimage, map_one])
      fun g p hp => by
        rw [map_mul, Units.val_mul, latMap_mul,
          (mem_parahoricUnits.mp hp) 0 (Finset.mem_singleton_self 0)]
  refine (finite_image_of_isLocallyConstant hlc hX).subset ?_
  rintro L ⟨hL, hY, ha, hb⟩
  obtain ⟨g, rfl⟩ := exists_eq_latMap_stdLattice_zero hL
  have hdeg := latIdx_latMap (K := K) hm g 0
  rw [add_zero] at hdeg
  refine ⟨φ.symm g, ⟨?_, ?_⟩, by simp⟩
  · rw [MulEquiv.apply_symm_apply, conj_mem_parahoricOrder_iff]
    intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    exact hY
  · rw [MulEquiv.apply_symm_apply, ← hdeg]
    exact ⟨ha, hb⟩

end Langlands.CentralDivision
