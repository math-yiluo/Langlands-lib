import Langlands.BushnellKutzko.StratumEquivalenceShift
import Langlands.BushnellKutzko.PureStratumApproximationCommonBasis
import Langlands.BushnellKutzko.SubfieldLayerLifting

/-! # Coordinates of a lattice chain in a relative splitting basis

For a lattice chain `𝓛` normalized by a field `E` and an `E`-basis `w` splitting it, membership
of `a • w j` in a lattice is read from the index of `w j` and the shift of `a`. This gives a
sufficient entrywise criterion for an `E`-linear endomorphism, written as a matrix in `w`, to
lie in a step of the endomorphism filtration.
-/

noncomputable section

open ValuativeRel
open scoped BigOperators

namespace Langlands.BushnellKutzko.RelativeSplitting

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)
  {π : 𝒪[F]} (hπ : Irreducible π)

/-! ### The shift of a scalar -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem shift_units (a : Eˣ) : StratumEquivalence.shift 𝓛 hL (a : E) = (𝓛.fieldShift E hL a).toAdd := by
  rw [StratumEquivalence.shift_of_ne_zero 𝓛 hL a.ne_zero]
  congr 2

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem shift_mul {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) :
    StratumEquivalence.shift 𝓛 hL (a * b) = StratumEquivalence.shift 𝓛 hL a + StratumEquivalence.shift 𝓛 hL b := by
  have h := shift_units 𝓛 hL (Units.mk0 a ha * Units.mk0 b hb)
  rw [Units.val_mul, Units.val_mk0, Units.val_mk0, map_mul] at h
  rw [h, StratumEquivalence.shift_of_ne_zero 𝓛 hL ha, StratumEquivalence.shift_of_ne_zero 𝓛 hL hb]
  rfl

/-- `a • v ∈ L_t` exactly when `t ≤ ν(v) + s(a)`. -/
theorem smul_mem_iff {a : E} (ha : a ≠ 0) {v : V} (hv : v ≠ 0) (t : ℤ) :
    a • v ∈ 𝓛.lattice t ↔ t ≤ 𝓛.index hπ v + StratumEquivalence.shift 𝓛 hL a := by
  rw [𝓛.mem_iff_le_index hπ (smul_ne_zero ha hv), StratumEquivalence.shift_of_ne_zero 𝓛 hL ha]
  have h := PureApproximation.index_smul_unit 𝓛 hL hπ (Units.mk0 a ha) hv
  rw [Units.val_mk0] at h
  rw [h]

theorem index_smul {a : E} (ha : a ≠ 0) {v : V} (hv : v ≠ 0) :
    𝓛.index hπ (a • v) = 𝓛.index hπ v + StratumEquivalence.shift 𝓛 hL a := by
  have h := PureApproximation.index_smul_unit 𝓛 hL hπ (Units.mk0 a ha) hv
  rw [Units.val_mk0] at h
  rw [h, StratumEquivalence.shift_of_ne_zero 𝓛 hL ha]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Elements of the integers of `E` have nonnegative shift. -/
theorem shift_nonneg_of_integer (x : subfieldIntegers F E) : 0 ≤ StratumEquivalence.shift 𝓛 hL (x : E) := by
  by_cases hx : (x : E) = 0
  · rw [hx]
    simp [StratumEquivalence.shift]
  · rw [StratumEquivalence.shift_of_ne_zero 𝓛 hL hx]
    exact 𝓛.fieldShift_nonneg_of_integral E hL (Units.mk0 (x : E) hx) x.property

section Uniformizer

variable [FiniteDimensional F E] {ϖ : subfieldIntegers F E} (hϖ : Irreducible ϖ)

include hϖ in
/-- The shift of a uniformizer of `E` is the period of the chain over the integers of `E`. -/
theorem shift_uniformizer :
    StratumEquivalence.shift 𝓛 hL (ϖ : E) = ((𝓛.subfieldChain E hL).period : ℤ) := by
  have h := shift_units 𝓛 hL (subfieldIntegerUnit E hϖ.ne_zero)
  rw [subfieldIntegerUnit_val] at h
  rw [h, 𝓛.subfieldChain_period_eq_shift E hL hϖ]

include hϖ in
/-- The shift of a nonzero scalar is a multiple of the period: `a = u ϖ^n` and
`s(a) = n e`. -/
theorem exists_factorization {a : E} (ha : a ≠ 0) :
    ∃ (n : ℤ) (u : (subfieldIntegers F E)ˣ),
      a = ((u : subfieldIntegers F E) : E) * (ϖ : E) ^ n ∧
      StratumEquivalence.shift 𝓛 hL a = n * ((𝓛.subfieldChain E hL).period : ℤ) := by
  obtain ⟨n, u, hu⟩ := subfieldUnit_factorization E hϖ (Units.mk0 a ha)
  refine ⟨n, u, ?_, ?_⟩
  · have h := congrArg (fun z : Eˣ => (z : E)) hu
    rw [Units.val_mk0, Units.val_mul, Units.val_zpow_eq_zpow_val] at h
    exact h
  · rw [StratumEquivalence.shift_of_ne_zero 𝓛 hL ha, 𝓛.fieldShift_eq_mul_of_factorization E hL hϖ.ne_zero hu,
      𝓛.subfieldChain_period_eq_shift E hL hϖ, mul_comm]

include hϖ in
theorem shift_zpow (n : ℤ) :
    StratumEquivalence.shift 𝓛 hL ((ϖ : E) ^ n) = n * ((𝓛.subfieldChain E hL).period : ℤ) := by
  have h := shift_units 𝓛 hL (subfieldIntegerUnit E hϖ.ne_zero ^ n)
  rw [Units.val_zpow_eq_zpow_val, subfieldIntegerUnit_val, map_zpow, Int.toAdd_zpow] at h
  rw [h, 𝓛.subfieldChain_period_eq_shift E hL hϖ, mul_comm]

include hϖ in
/-- A scalar of nonnegative shift is an integer of `E`. -/
theorem exists_integer_of_shift_nonneg {a : E} (h : 0 ≤ StratumEquivalence.shift 𝓛 hL a) :
    ∃ x : subfieldIntegers F E, (x : E) = a := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha]; rfl⟩
  obtain ⟨n, u, hu, hs⟩ := exists_factorization 𝓛 hL hϖ ha
  have hpos : (0 : ℤ) < ((𝓛.subfieldChain E hL).period : ℤ) := by
    exact_mod_cast (𝓛.subfieldChain E hL).period_pos
  have hn : 0 ≤ n := by
    rw [hs] at h
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    omega
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  refine ⟨(u : subfieldIntegers F E) * ϖ ^ k, ?_⟩
  rw [hu, zpow_natCast]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
/-- An integer of `E` with positive shift lies in the maximal ideal. -/
theorem not_isUnit_of_shift_pos {x : subfieldIntegers F E} (h : 0 < StratumEquivalence.shift 𝓛 hL (x : E)) :
    ¬ IsUnit x := by
  rintro ⟨u, rfl⟩
  have h0 := 𝓛.fieldShift_integerUnit E hL u
  have h1 := shift_units 𝓛 hL (subfieldIntegerUnits E u)
  change StratumEquivalence.shift 𝓛 hL (((u : subfieldIntegers F E) : E)) = _ at h1
  rw [h1] at h
  change (0 : ℤ) < (𝓛.fieldShift E hL (subfieldIntegerUnits E u)).toAdd at h
  change (𝓛.fieldShift E hL (subfieldIntegerUnits E u)).toAdd = 0 at h0
  omega

end Uniformizer

/-! ### Splitting families -/

variable (E) in
/-- A family `w` splits the chain relative to `E`: a lattice containing `∑ c j • w j` contains
every term. This is `RelSplits` for an arbitrary finite index type. -/
def Splits {ι : Type*} [Fintype ι] (w : ι → V) : Prop :=
  ∀ (t : ℤ) (c : ι → E), ∑ j, c j • w j ∈ 𝓛.lattice t → ∀ j, c j • w j ∈ 𝓛.lattice t

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra F E] [IsScalarTower F E V] in
theorem splits_of_relSplits {n : ℕ} {w : Fin n → V} (h : RelSplits (L := E) 𝓛 w) :
    Splits E 𝓛 w := h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra F E] [IsScalarTower F E V] in
theorem Splits.reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → V}
    (h : Splits E 𝓛 w) (e : κ ≃ ι) : Splits E 𝓛 (w ∘ e) := by
  intro t c hc k
  have hsum : ∑ j, c (e.symm j) • w j ∈ 𝓛.lattice t := by
    rw [← Equiv.sum_comp e]
    simpa using hc
  simpa using h t (fun j => c (e.symm j)) hsum (e k)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra F E] [IsScalarTower F E V] in
theorem Splits.smul {ι : Type*} [Fintype ι] {w : ι → V}
    (h : Splits E 𝓛 w) (u : ι → E) : Splits E 𝓛 (fun j => u j • w j) := by
  intro t c hc j
  have hsum : ∑ j, (c j * u j) • w j ∈ 𝓛.lattice t := by
    simpa only [mul_smul] using hc
  simpa only [mul_smul] using h t (fun j => c j * u j) hsum j

section Basis

variable {ι : Type*} [Fintype ι] {w : Module.Basis ι E V} (hw : Splits E 𝓛 w)

include hw in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra F E] [IsScalarTower F E V] in
theorem repr_smul_mem {v : V} {t : ℤ} (hv : v ∈ 𝓛.lattice t) (j : ι) :
    w.repr v j • w j ∈ 𝓛.lattice t :=
  hw t (fun j => w.repr v j) ((w.sum_repr v).symm ▸ hv) j

include hw in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra F E] [IsScalarTower F E V] in
theorem mem_lattice_iff {v : V} {t : ℤ} :
    v ∈ 𝓛.lattice t ↔ ∀ j, w.repr v j • w j ∈ 𝓛.lattice t := by
  refine ⟨fun hv j => repr_smul_mem 𝓛 hw hv j, fun h => ?_⟩
  rw [← w.sum_repr v]
  exact Submodule.sum_mem _ fun j _ => h j

variable [DecidableEq ι]

include hw in
/-- **Entrywise criterion.** Let `X` be a matrix over `E` such that every nonzero entry
`X j l` satisfies `ν(w l) + s ≤ ν(w j) + s(X j l)`. Then the `E`-linear endomorphism with
matrix `X` in the basis `w` lies in step `s` of the endomorphism filtration. -/
theorem toLin_mem_endFiltration (X : Matrix ι ι E) (s : ℤ)
    (hX : ∀ j l, X j l ≠ 0 →
      𝓛.index hπ (w l) + s ≤ 𝓛.index hπ (w j) + StratumEquivalence.shift 𝓛 hL (X j l)) :
    (Matrix.toLin w w X).restrictScalars F ∈ 𝓛.endFiltration s := by
  intro t v hv
  rw [LinearMap.coe_restrictScalars, Matrix.toLin_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hXjl : X j l = 0
  · rw [hXjl, zero_mul, zero_smul]
    exact Submodule.zero_mem _
  by_cases hr : w.repr v l = 0
  · rw [hr, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  have h1 := (smul_mem_iff 𝓛 hL hπ hr (w.ne_zero l) t).mp (repr_smul_mem 𝓛 hw hv l)
  rw [smul_mem_iff 𝓛 hL hπ (mul_ne_zero hXjl hr) (w.ne_zero j), shift_mul 𝓛 hL hXjl hr]
  have h2 := hX j l hXjl
  omega

include hw in
/-- The converse of the entrywise criterion for a single entry. -/
theorem entry_of_toLin_mem_endFiltration {X : Matrix ι ι E} {s : ℤ}
    (h : (Matrix.toLin w w X).restrictScalars F ∈ 𝓛.endFiltration s) (j l : ι)
    (hX : X j l ≠ 0) :
    𝓛.index hπ (w l) + s ≤ 𝓛.index hπ (w j) + StratumEquivalence.shift 𝓛 hL (X j l) := by
  have h1 := h _ (w l) (𝓛.mem_lattice_index hπ (w.ne_zero l))
  rw [LinearMap.coe_restrictScalars, Matrix.toLin_self] at h1
  have h2 := hw _ (fun j => X j l) h1 j
  exact (smul_mem_iff 𝓛 hL hπ hX (w.ne_zero j) _).mp h2

end Basis

end Langlands.BushnellKutzko.RelativeSplitting
