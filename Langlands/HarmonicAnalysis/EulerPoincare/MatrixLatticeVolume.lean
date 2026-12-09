import Langlands.HarmonicAnalysis.EulerPoincare.AdditiveConductor
import Langlands.Algebra.DivisionMatrixReducedTrace
import Langlands.Algebra.DivisionParahoric
import Langlands.HarmonicAnalysis.UnitConjugation.ReducedTraceUnitHaar

/-! # Volumes of the standard lattices of `M_m(D)` for the self-dual measure -/

noncomputable section

open MeasureTheory ValuativeRel Langlands.CentralDivision Langlands.HarmonicAnalysis.UnitConjugation
open scoped Pointwise ENNReal

namespace Langlands.HarmonicAnalysis.EulerPoincare

universe u

section SelfDual

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [CompactOpenExhaustion X]
  [MeasurableSpace X] [BorelSpace X] {e : X → X → ℂ}

/-- For the self-dual measure, a compact open subgroup and its annihilator have volumes with
product one. -/
theorem measureReal_mul_measureReal_annihilator (he : IsSelfDualBicharacter e)
    (L : AddSubgroup X) (hLc : IsCompact (L : Set X)) (hLo : IsOpen (L : Set X)) :
    (selfDualMeasure e).real (L : Set X) *
      (selfDualMeasure e).real (he.annihilator (L : Set X) : Set X) = 1 := by
  have := isAddHaarMeasure_selfDualMeasure he
  set μ := selfDualMeasure e
  have hAo : IsOpen (he.annihilator (L : Set X) : Set X) := he.isOpen_annihilator hLc
  have h1 := bicharacterFourier_bicharacterFourier_selfDualMeasure he
    (indicator_one_mem_schwartzBruhatSubmodule L hLc hLo) 0
  have h2 : bicharacterFourier μ e ((L : Set X).indicator fun _ => (1 : ℂ)) =
      fun y => (μ.real (L : Set X) : ℂ) *
        (he.annihilator (L : Set X) : Set X).indicator (fun _ => (1 : ℂ)) y := by
    funext y
    rw [BicharacterFourier.Internal.bicharacterFourier_indicator μ he L hLo y]
    by_cases hy : y ∈ (he.annihilator (L : Set X) : Set X)
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [h2, bicharacterFourier_const_mul,
    BicharacterFourier.Internal.bicharacterFourier_indicator μ he _ hAo 0,
    Set.indicator_of_mem (he.annihilator _).zero_mem, neg_zero,
    Set.indicator_of_mem L.zero_mem] at h1
  exact_mod_cast h1

end SelfDual

section Counting

variable {V α : Type*} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V]

/-- A set that is the disjoint union of finitely many translates `g_a + P` of a measurable set
`P`, indexed by the values `a ∈ A` of a map `Φ`, has measure `#A · μ P` for a
translation-invariant measure `μ`. -/
theorem measure_eq_ncard_mul_of_addFibres (μ : Measure V) [μ.IsAddLeftInvariant] {P : Set V}
    (hP : MeasurableSet P) {X : Set V} (Φ : V → α) {A : Set α} (hA : A.Finite)
    (hX : X ⊆ Φ ⁻¹' A) (hfib : ∀ a ∈ A, ∃ g : V, X ∩ Φ ⁻¹' {a} = g +ᵥ P) :
    μ X = A.ncard * μ P := by
  classical
  choose! g hg using hfib
  have hXeq : X = ⋃ a ∈ hA.toFinset, X ∩ Φ ⁻¹' {a} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.Finite.mem_toFinset, exists_prop]
    exact ⟨fun hx => ⟨Φ x, hX hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  rw [hXeq, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun a ha => by
        rw [hg a ((Set.Finite.mem_toFinset hA).mp ha), measure_vadd]]
    rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card A hA]
  · intro a _ b _ hab
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      ((Set.disjoint_singleton.mpr hab).preimage Φ)
  · intro a ha
    rw [hg a ((Set.Finite.mem_toFinset hA).mp ha)]
    exact hP.const_vadd _

/-- **Counting through a reduction map.** Let `P ≤ H` be subgroups and `Φ` a map whose fibres on
`H` are the cosets of `P`. For a finite set `S` of values of `Φ` on `H`, the part of `H` mapped
into `S` has measure `#S · μ P`. -/
theorem measure_inter_preimage_eq_ncard_mul (μ : Measure V) [μ.IsAddLeftInvariant]
    (H P : AddSubgroup V) (hPH : P ≤ H) (hP : MeasurableSet (P : Set V)) (Φ : V → α)
    (hΦ : ∀ x ∈ H, ∀ x' ∈ H, Φ x = Φ x' ↔ x - x' ∈ P) {S : Set α} (hS : S.Finite)
    (hSΦ : S ⊆ Φ '' H) :
    μ ((H : Set V) ∩ Φ ⁻¹' S) = S.ncard * μ P := by
  apply measure_eq_ncard_mul_of_addFibres μ hP Φ hS Set.inter_subset_right
  intro a ha
  obtain ⟨x₀, hx₀, rfl⟩ := hSΦ ha
  refine ⟨x₀, Set.ext fun x => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
    Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨⟨hx, -⟩, hxe⟩
    exact ⟨x - x₀, (hΦ x hx x₀ hx₀).mp hxe, add_sub_cancel x₀ x⟩
  · rintro ⟨p, hp, rfl⟩
    have hx : x₀ + p ∈ H := H.add_mem hx₀ (hPH hp)
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · show Φ (x₀ + p) ∈ S
      rw [(hΦ _ hx x₀ hx₀).mpr (by rwa [add_sub_cancel_left])]
      exact ha
    · exact (hΦ _ hx x₀ hx₀).mpr (by rwa [add_sub_cancel_left])

end Counting

section MatrixLattice

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ}

variable (K D m) in
/-- The additive subgroup `M_m(𝔭_D^j)` of matrices with all entries in `𝔭_D^j`. -/
def matLattice (j : ℤ) : AddSubgroup (Matrix (Fin m) (Fin m) D) where
  carrier := {X | ∀ a b, X a b ∈ lattice K D j}
  zero_mem' _ _ := (lattice K D j).zero_mem
  add_mem' hX hY a b := (lattice K D j).add_mem (hX a b) (hY a b)
  neg_mem' hX a b := (lattice K D j).neg_mem (hX a b)

theorem mem_matLattice {j : ℤ} {X : Matrix (Fin m) (Fin m) D} :
    X ∈ matLattice K D m j ↔ ∀ a b, X a b ∈ lattice K D j := Iff.rfl

theorem matLattice_antitone {i j : ℤ} (hij : i ≤ j) : matLattice K D m j ≤ matLattice K D m i :=
  fun _ hX a b => lattice_antitone hij (hX a b)

open Classical in
variable (K D) in
/-- The residue of an element of `D`: its image in the residue field `k_D` if it is integral,
and `0` otherwise. -/
def resD (y : D) : residue K D :=
  if h : y ∈ integers K D then residueMap K D ⟨y, h⟩ else 0

/-- Two integral elements have the same residue exactly when their difference lies in `𝔭_D`. -/
theorem resD_eq_resD_iff {y y' : D} (hy : y ∈ lattice K D 0) (hy' : y' ∈ lattice K D 0) :
    resD K D y = resD K D y' ↔ y - y' ∈ lattice K D 1 := by
  have hy1 : y ∈ integers K D := mem_lattice_zero_iff_le_one.mp hy
  have hy1' : y' ∈ integers K D := mem_lattice_zero_iff_le_one.mp hy'
  simp only [resD, hy1, hy1', ↓reduceDIte]
  rw [← sub_eq_zero, ← map_sub, residueMap_eq_zero_iff_mem_lattice_one]
  rfl

theorem exists_resD_eq (z : residue K D) : ∃ y ∈ lattice K D 0, resD K D y = z := by
  obtain ⟨x, rfl⟩ := residueMap_surjective (K := K) (D := D) z
  exact ⟨x, coe_mem_lattice_zero x, by simp only [resD, x.2, ↓reduceDIte]⟩

variable (K D m) in
/-- The reduction of a matrix in `M_m(𝔭_D^j)`: the residues of the entries of `ϖ^{-j} X`. -/
def matResidue (j : ℤ) (X : Matrix (Fin m) (Fin m) D) : Matrix (Fin m) (Fin m) (residue K D) :=
  Matrix.of fun a b => resD K D (uniformizer K D ^ (-j) * X a b)

theorem matResidue_apply (j : ℤ) (X : Matrix (Fin m) (Fin m) D) (a b : Fin m) :
    matResidue K D m j X a b = resD K D (uniformizer K D ^ (-j) * X a b) := rfl

theorem uniformizer_zpow_neg_mul_mem_lattice_iff (j k : ℤ) (y : D) :
    uniformizer K D ^ (-j) * y ∈ lattice K D k ↔ y ∈ lattice K D (j + k) := by
  have := uniformizer_zpow_mul_mem_lattice_iff (K := K) (D := D) (-j) (j + k) y
  rwa [show j + k + -j = k by ring] at this

/-- On `M_m(𝔭_D^j)` the fibres of the reduction are the cosets of `M_m(𝔭_D^{j+1})`. -/
theorem matResidue_eq_iff {j : ℤ} {X X' : Matrix (Fin m) (Fin m) D}
    (hX : X ∈ matLattice K D m j) (hX' : X' ∈ matLattice K D m j) :
    matResidue K D m j X = matResidue K D m j X' ↔ X - X' ∈ matLattice K D m (j + 1) := by
  rw [← Matrix.ext_iff]
  constructor
  · intro h a b
    have h1 := (resD_eq_resD_iff
      ((uniformizer_zpow_neg_mul_mem_lattice_iff j 0 _).mpr (by rw [add_zero]; exact hX a b))
      ((uniformizer_zpow_neg_mul_mem_lattice_iff j 0 _).mpr (by rw [add_zero]; exact hX' a b))).mp
      (h a b)
    rw [← mul_sub, uniformizer_zpow_neg_mul_mem_lattice_iff] at h1
    exact h1
  · intro h a b
    rw [matResidue_apply, matResidue_apply, resD_eq_resD_iff
      ((uniformizer_zpow_neg_mul_mem_lattice_iff j 0 _).mpr (by rw [add_zero]; exact hX a b))
      ((uniformizer_zpow_neg_mul_mem_lattice_iff j 0 _).mpr (by rw [add_zero]; exact hX' a b)),
      ← mul_sub, uniformizer_zpow_neg_mul_mem_lattice_iff]
    exact h a b

/-- The reduction of `M_m(𝔭_D^j)` is onto `M_m(k_D)`. -/
theorem exists_matResidue_eq (j : ℤ) (M : Matrix (Fin m) (Fin m) (residue K D)) :
    ∃ X ∈ matLattice K D m j, matResidue K D m j X = M := by
  choose y hy hyM using fun a b => exists_resD_eq (K := K) (D := D) (M a b)
  refine ⟨Matrix.of fun a b => uniformizer K D ^ j * y a b, fun a b => ?_, ?_⟩
  · have := (uniformizer_zpow_mul_mem_lattice_iff (K := K) (D := D) j 0 (y a b)).mpr (hy a b)
    rwa [zero_add] at this
  · ext a b
    rw [matResidue_apply, Matrix.of_apply, ← mul_assoc,
      ← zpow_add₀ (uniformizer_ne_zero K D), neg_add_cancel, zpow_zero, one_mul, hyM]

/-- Multiplication by a nonzero element of order `k` shifts the lattices by `k`. -/
theorem mul_mem_lattice_iff_of_ne_zero {x : D} (hx : x ≠ 0) (j : ℤ) (y : D) :
    x * y ∈ lattice K D (j + ordD K D x) ↔ y ∈ lattice K D j := by
  by_cases hy : y = 0
  · simp [hy, (lattice K D _).zero_mem]
  rw [mem_lattice_iff_of_ne_zero (mul_ne_zero hx hy), mem_lattice_iff_of_ne_zero hy,
    ordD_mul hx hy]
  omega

end MatrixLattice

section Algebra

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ}
  {B : Type u} [Ring B] [Algebra K B]

variable (K D) in
/-- The preimage `e⁻¹ M_m(𝔭_D^j)` in `B` of the standard lattice of `M_m(D)`. -/
def algLattice (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (j : ℤ) : AddSubgroup B where
  carrier := {x | e x ∈ matLattice K D m j}
  zero_mem' := by
    change e 0 ∈ matLattice K D m j
    rw [map_zero]
    exact (matLattice K D m j).zero_mem
  add_mem' {x y} hx hy := by
    change e (x + y) ∈ matLattice K D m j
    rw [map_add]
    exact (matLattice K D m j).add_mem hx hy
  neg_mem' {x} hx := by
    change e (-x) ∈ matLattice K D m j
    rw [map_neg]
    exact (matLattice K D m j).neg_mem hx

theorem mem_algLattice {e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D} {j : ℤ} {x : B} :
    x ∈ algLattice K D e j ↔ ∀ a b, e x a b ∈ lattice K D j := Iff.rfl

theorem algLattice_antitone (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) {i j : ℤ} (hij : i ≤ j) :
    algLattice K D e j ≤ algLattice K D e i :=
  fun _ hx => matLattice_antitone hij hx

section Topology

variable [TopologicalSpace D] [IsModuleTopology K D] [TopologicalSpace B] [IsModuleTopology K B]

variable (K D) in
/-- An algebra isomorphism `B ≃ M_m(D)` is a homeomorphism for the module topologies. -/
def algEquivHomeomorph (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    B ≃ₜ Matrix (Fin m) (Fin m) D :=
  letI : IsModuleTopology K (Matrix (Fin m) (Fin m) D) :=
    inferInstanceAs (IsModuleTopology K (Fin m → Fin m → D))
  haveI := IsModuleTopology.toContinuousAdd K D
  haveI := IsModuleTopology.toContinuousSMul K D
  haveI := IsModuleTopology.toContinuousAdd K B
  haveI := IsModuleTopology.toContinuousSMul K B
  { e.toEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearEquiv.toLinearMap
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMap e.symm.toLinearEquiv.toLinearMap }

theorem algLattice_eq_preimage (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (j : ℤ) :
    (algLattice K D e j : Set B) =
      algEquivHomeomorph K D e ⁻¹'
        {X : Matrix (Fin m) (Fin m) D | ∀ a b, X a b ∈ lattice K D ((fun _ _ => j) a b)} := rfl

theorem isOpen_algLattice (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (j : ℤ) :
    IsOpen (algLattice K D e j : Set B) := by
  rw [algLattice_eq_preimage]
  exact (isOpen_setOf_entries _).preimage (algEquivHomeomorph K D e).continuous

theorem isCompact_algLattice (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (j : ℤ) :
    IsCompact (algLattice K D e j : Set B) := by
  rw [algLattice_eq_preimage, Homeomorph.isCompact_preimage]
  exact isCompact_setOf_entries _

end Topology

/-- **Counting in `B`.** For a translation-invariant measure on `B` for which
`e⁻¹ M_m(𝔭_D^{j+1})` is measurable, and a set `S` of residue matrices, the elements `x` of `e⁻¹ M_m(𝔭_D^j)` whose reduction lies in `S` form a set of
measure `#S · μ(e⁻¹ M_m(𝔭_D^{j+1}))`. -/
theorem measure_algLattice_inter_preimage [MeasurableSpace B] [MeasurableAdd B]
    (μ : Measure B) [μ.IsAddLeftInvariant] (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (j : ℤ)
    (hmeas : MeasurableSet (algLattice K D e (j + 1) : Set B))
    (S : Set (Matrix (Fin m) (Fin m) (residue K D))) :
    μ ((algLattice K D e j : Set B) ∩ (fun x => matResidue K D m j (e x)) ⁻¹' S) =
      S.ncard * μ (algLattice K D e (j + 1)) := by
  apply measure_inter_preimage_eq_ncard_mul μ _ _
    (algLattice_antitone e (by omega : j ≤ j + 1)) hmeas
  · intro x hx x' hx'
    rw [matResidue_eq_iff hx hx', ← map_sub]
    rfl
  · exact S.toFinite
  · intro M _
    obtain ⟨X, hX, hXM⟩ := exists_matResidue_eq (K := K) (D := D) j M
    refine ⟨e.symm X, ?_, ?_⟩
    · change e (e.symm X) ∈ matLattice K D m j
      rw [AlgEquiv.apply_symm_apply]
      exact hX
    · change matResidue K D m j (e (e.symm X)) = M
      rw [AlgEquiv.apply_symm_apply, hXM]

/-- Consecutive standard lattices of `B`: for a translation-invariant measure `μ` for which
`e⁻¹ M_m(𝔭^{j+1})` is measurable, `μ(e⁻¹ M_m(𝔭^j)) = Q^{m²} μ(e⁻¹ M_m(𝔭^{j+1}))` with
`Q = #k_D`. -/
theorem measure_algLattice_eq_card_mul [MeasurableSpace B] [MeasurableAdd B]
    (μ : Measure B) [μ.IsAddLeftInvariant] (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (j : ℤ)
    (hmeas : MeasurableSet (algLattice K D e (j + 1) : Set B)) :
    μ (algLattice K D e j) = (Nat.card (residue K D) : ℝ≥0∞) ^ (m * m) *
      μ (algLattice K D e (j + 1)) := by
  have h := measure_algLattice_inter_preimage μ e j hmeas Set.univ
  have hcard : Nat.card (Matrix (Fin m) (Fin m) (residue K D)) =
      Nat.card (residue K D) ^ (m * m) := by
    simp [Matrix, Nat.card_fun, ← pow_mul]
  rw [Set.preimage_univ, Set.inter_univ, Set.ncard_univ, hcard] at h
  rw [h]
  push_cast
  ring

end Algebra

section SelfDualVolume

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ}
  {B : Type u} [Ring B] [Algebra K B] [FiniteDimensional K B] [Algebra.IsCentral K B]
  [IsSimpleRing B]

theorem ordK_zpow {a : K} (ha : a ≠ 0) (k : ℤ) : ordK K (a ^ k) = k * ordK K a := by
  rcases k with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, ordK_pow ha]
  · rw [zpow_negSucc, ordK_inv (pow_ne_zero _ ha), ordK_pow ha, Int.negSucc_eq]
    push_cast
    ring

theorem algebraMap_mem_lattice_zero {y : K} (hy : y ∈ 𝒪[K]) :
    algebraMap K D y ∈ lattice K D 0 := by
  by_cases h0 : y = 0
  · rw [h0, map_zero]
    exact (lattice K D 0).zero_mem
  rw [mem_lattice_iff_of_ne_zero ((map_ne_zero _).mpr h0), ordD_algebraMap]
  exact mul_nonneg (Int.natCast_nonneg _) ((mem_integer_iff_ordK h0).mp hy)

variable [TopologicalSpace B] [IsModuleTopology K B]

/-- The bicharacter `(x, y) ↦ ψ(Trd(x y))` of a central simple algebra is self-dual. -/
theorem isSelfDualBicharacter_reducedTrace (ψ : UnitaryAdditiveCharacter K) :
    IsSelfDualBicharacter (pairingCharacter ψ (CentralSimple.reducedTracePairing K B)) :=
  isSelfDualBicharacter_pairingCharacter ψ CentralSimple.reducedTracePairing_isSymm
    CentralSimple.reducedTracePairing_nondegenerate

/-- **The dual of `e⁻¹ M_m(𝒪_D)`.** For `m > 0` and the pairing `ψ(Trd(x y))`, the annihilator of
`e⁻¹ M_m(𝒪_D)` is `e⁻¹ M_m(𝔭_D^{c d + 1 - d})`, where `c` is the conductor exponent of `ψ` and
`d` the reduced degree of `D`. -/
theorem mem_annihilator_algLattice_zero_iff (hm : 0 < m) (ψ : UnitaryAdditiveCharacter K)
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (z : B) :
    z ∈ (isSelfDualBicharacter_reducedTrace (B := B) ψ).annihilator
        (algLattice K D e 0 : Set B) ↔
      z ∈ algLattice K D e (additiveConductorExp ψ * CentralSimple.reducedDegree K D + 1 -
        CentralSimple.reducedDegree K D) := by
  set c := additiveConductorExp ψ
  set d := CentralSimple.reducedDegree K D
  have hϖ : baseUniformizer K D ≠ 0 := baseUniformizer_ne_zero (K := K) (D := D)
  set u : K := baseUniformizer K D ^ (-c)
  have hu : u ≠ 0 := zpow_ne_zero _ hϖ
  have hordu : ordK K u = -c := by rw [ordK_zpow hϖ, ordK_baseUniformizer, mul_one]
  have hu' : algebraMap K D u ≠ 0 := (map_ne_zero _).mpr hu
  have hshift : ∀ w : D, algebraMap K D u * w ∈ lattice K D (1 - d) ↔
      w ∈ lattice K D (c * d + 1 - d) := by
    intro w
    have := mul_mem_lattice_iff_of_ne_zero (K := K) hu' (c * d + 1 - d) w
    rwa [ordD_algebraMap, hordu, show (c * d + 1 - d : ℤ) + d * -c = 1 - d by ring] at this
  have he_smul : ∀ a b, e (u • z) a b = algebraMap K D u * e z a b := by
    intro a b
    rw [map_smul, Matrix.smul_apply, Algebra.smul_def]
  have htr : ∀ x : B, CentralSimple.reducedTraceLinear K B (x * (u • z)) =
      u * CentralSimple.reducedTraceLinear K B (x * z) := by
    intro x
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have hiff := forall_valuation_reducedTrace_mul_le_one_iff_matrix hm e (u • z)
  rw [IsSelfDualBicharacter.mem_annihilator, mem_algLattice]
  simp only [SetLike.mem_coe, pairingCharacter_apply, CentralSimple.reducedTracePairing_apply,
    Circle.coe_eq_one]
  constructor
  · intro h a b
    rw [← hshift, ← he_smul]
    refine hiff.mp (fun x hx => ?_) a b
    rw [htr]
    have hw : ∀ y ∈ 𝒪[K], ψ (CentralSimple.reducedTraceLinear K B (x * z) * y) = 1 := by
      intro y hy
      have hyx : y • x ∈ algLattice K D e 0 := by
        intro a b
        rw [map_smul, Matrix.smul_apply, Algebra.smul_def]
        simpa using mul_mem_lattice (algebraMap_mem_lattice_zero hy) (hx a b)
      have := h (y • x) hyx
      rwa [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm] at this
    by_cases h0 : CentralSimple.reducedTraceLinear K B (x * z) = 0
    · rw [h0, mul_zero, map_zero]
      exact zero_le
    have hc := ((additiveConductorExp_spec ψ _).mp hw).resolve_left h0
    exact (mem_integer_iff_ordK (mul_ne_zero hu h0)).mpr (by rw [ordK_mul hu h0, hordu]; omega)
  · intro h x hx
    have hv := hiff.mpr (fun a b => by rw [he_smul, hshift]; exact h a b) x hx
    rw [htr] at hv
    have hw := (additiveConductorExp_spec ψ (CentralSimple.reducedTraceLinear K B (x * z))).mpr
      ?_ 1 (one_mem _)
    · rwa [mul_one] at hw
    by_cases h0 : CentralSimple.reducedTraceLinear K B (x * z) = 0
    · exact Or.inl h0
    right
    have := (mem_integer_iff_ordK (mul_ne_zero hu h0)).mp hv
    rw [ordK_mul hu h0, hordu] at this
    omega

variable [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace B] [BorelSpace B]

/-- **The volume of `e⁻¹ M_m(𝒪_D)`.** For `m > 0` and the self-dual measure `μ` of `ψ(Trd(x y))` on `B`,
`μ(e⁻¹ M_m(𝒪_D))² = Q^{m² (c d + 1 - d)}`, where `Q` is the order of the residue field of `D`,
`d` its reduced degree and `c` the conductor exponent of `ψ`. -/
theorem measureReal_algLattice_zero_sq (hm : 0 < m) (ψ : UnitaryAdditiveCharacter K)
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    (selfDualMeasure (pairingCharacter ψ (CentralSimple.reducedTracePairing K B))).real
        (algLattice K D e 0 : Set B) ^ 2 =
      (Nat.card (residue K D) : ℝ) ^ ((m * m : ℤ) * (additiveConductorExp ψ *
        CentralSimple.reducedDegree K D + 1 - CentralSimple.reducedDegree K D)) := by
  let : IsFiniteDimensionalOverLocalField K B := ⟨inferInstance, inferInstance⟩
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing K B
  have he := isSelfDualBicharacter_reducedTrace (B := B) ψ
  set μ := selfDualMeasure (pairingCharacter ψ (CentralSimple.reducedTracePairing K B))
  have := isAddHaarMeasure_selfDualMeasure he
  set Q : ℝ := (Nat.card (residue K D) : ℝ)
  have hQ : 0 < Q := Nat.cast_pos.mpr Nat.card_pos
  have hrel : ∀ j : ℤ, μ.real (algLattice K D e j) =
      Q ^ (m * m) * μ.real (algLattice K D e (j + 1)) := by
    intro j
    rw [measureReal_def, measure_algLattice_eq_card_mul μ e j
      (isOpen_algLattice e (j + 1)).measurableSet, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, measureReal_def]
  have hclosed : ∀ j : ℤ, μ.real (algLattice K D e j) =
      Q ^ (-((m * m : ℤ) * j)) * μ.real (algLattice K D e 0) := by
    intro j
    induction j using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h := hrel k
      rw [ih] at h
      have hQm : Q ^ (m * m) ≠ 0 := pow_ne_zero _ hQ.ne'
      have : μ.real (algLattice K D e (k + 1)) =
          (Q ^ (m * m))⁻¹ * (Q ^ (-((m * m : ℤ) * k)) * μ.real (algLattice K D e 0)) := by
        rw [h, ← mul_assoc, inv_mul_cancel₀ hQm, one_mul]
      rw [this, ← mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hQ.ne']
      congr 1
      push_cast
      ring
    | pred k ih =>
      have h := hrel (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at h
      rw [h, ← mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_add₀ hQ.ne']
      congr 1
      push_cast
      ring
  set k := additiveConductorExp ψ * (CentralSimple.reducedDegree K D : ℤ) + 1 -
    CentralSimple.reducedDegree K D
  have hann : (he.annihilator (algLattice K D e 0 : Set B) : Set B) = algLattice K D e k := by
    ext z
    exact mem_annihilator_algLattice_zero_iff hm ψ e z
  have hprod := measureReal_mul_measureReal_annihilator he (algLattice K D e 0)
    (isCompact_algLattice e 0) (isOpen_algLattice e 0)
  rw [hann, hclosed k] at hprod
  have hQk : Q ^ ((m * m : ℤ) * k) * Q ^ (-((m * m : ℤ) * k)) = 1 := by
    rw [← zpow_add₀ hQ.ne', add_neg_cancel, zpow_zero]
  change μ.real (algLattice K D e 0 : Set B) *
    (Q ^ (-((m * m : ℤ) * k)) * μ.real (algLattice K D e 0 : Set B)) = 1 at hprod
  linear_combination (Q ^ ((m * m : ℤ) * k)) * hprod -
    (μ.real (algLattice K D e 0 : Set B)) ^ 2 * hQk

end SelfDualVolume

end Langlands.HarmonicAnalysis.EulerPoincare
