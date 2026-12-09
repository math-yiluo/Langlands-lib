import Langlands.Algebra.LocalDivisionReducedDegree
import Langlands.Algebra.LocalDivisionLattices

/-! # A uniformizer of a local division algebra

Let `K` be a nonarchimedean local field and `D` a finite-dimensional central division algebra
over `K` of reduced degree `d`. The integer order `ordD` of `D` (the order of the reduced norm)
takes the value `1`, so it maps `Dˣ` onto `ℤ`. In this normalization a uniformizer of `K` has
order `d`: the ramification index and the residue degree of `D` over `K` are both `d`.

The proof uses a subfield `E ⊆ D` of degree `d` whose residue field is the full residue field of
`D` (`exists_localDivision_fullResidue_reducedDegree_cyclic_subfield`). Over such a subfield, `D`
is spanned by `d` representatives of the valuation layers `exp (-i)`, `i < d`, where a layer
that is not attained contributes `0` (`localDivisionSubfield_layer_span_eq_top`). As `D` has
dimension `d` over `E`, these `d` elements are linearly independent, hence nonzero, so every
layer `i < d` is attained; for `d ≥ 2` this includes the layer `1`. For `d = 1` a uniformizer of
`K` has order `1` in `D`.
-/

noncomputable section

namespace Langlands.CentralDivision

open ValuativeRel
open scoped WithZero

universe u

variable (K D : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

/-- Over a full-residue subfield of degree `d`, every layer representative `i < d` is nonzero. -/
theorem localDivisionValuationLayerRepresentative_ne_zero_of_subfield {L : Type u} [Field L]
    [Algebra K L] [FiniteDimensional K L] (ι : L →ₐ[K] D)
    (hsurj : Function.Surjective (localDivisionSubfieldResidueMap K D ι))
    (hdeg : Module.finrank K L = CentralSimple.reducedDegree K D)
    (i : Fin (CentralSimple.reducedDegree K D)) :
    localDivisionValuationLayerRepresentative K D i.val ≠ 0 := by
  let := localDivisionSubfieldLeftModule K D ι
  have : IsScalarTower K L D := ⟨fun k l x => by
    change ι (k • l) * x = k • (ι l * x)
    rw [map_smul, smul_mul_assoc]⟩
  have : FiniteDimensional L D := Module.Finite.of_restrictScalars_finite K L D
  have hspan := localDivisionSubfield_layer_span_eq_top K D ι hsurj
  have hdim := Module.finrank_mul_finrank K L D
  rw [CentralSimple.finrank_eq_reducedDegree_mul_self K D, hdeg] at hdim
  have hpos := CentralSimple.reducedDegree_pos K D
  have hED : Module.finrank L D = CentralSimple.reducedDegree K D :=
    Nat.eq_of_mul_eq_mul_left hpos hdim
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
    (by rw [Fintype.card_fin, hED])
  exact hli.ne_zero i

/-- The reduced-norm valuation of `D` attains the value `exp (-1)`. -/
theorem exists_localReducedNormIntValuation_eq_exp_neg_one :
    ∃ x : D, localReducedNormIntValuation K D x = WithZero.exp (-1) := by
  classical
  by_cases hd : CentralSimple.reducedDegree K D = 1
  · obtain ⟨p, -, -, hp⟩ := exists_localDivision_scalar_valuation_step K D
    exact ⟨_, by rw [hp, hd]; rfl⟩
  obtain ⟨b, -, hsurj, hdeg, -, -⟩ :=
    exists_localDivision_fullResidue_reducedDegree_cyclic_subfield K D
  let := residueGeneratorField K D (b : D)
  have : FiniteDimensional K (residueGeneratorSubalgebra K D (b : D)) :=
    FiniteDimensional.of_injective (residueGeneratorSubalgebra K D (b : D)).val.toLinearMap
      Subtype.val_injective
  have h1 : 1 < CentralSimple.reducedDegree K D := by
    have := CentralSimple.reducedDegree_pos K D
    omega
  have hne := localDivisionValuationLayerRepresentative_ne_zero_of_subfield K D
    (residueGeneratorSubalgebra K D (b : D)).val hsurj hdeg ⟨1, h1⟩
  by_contra hcon
  apply hne
  simp only [localDivisionValuationLayerRepresentative]
  rw [dite_eq_right_iff.mpr]
  intro h
  exact absurd (by simpa using h) hcon

/-- `D` has an element of order `1`. -/
theorem exists_ordD_eq_one : ∃ ϖ : D, ϖ ≠ 0 ∧ ordD K D ϖ = 1 := by
  obtain ⟨x, hx⟩ := exists_localReducedNormIntValuation_eq_exp_neg_one K D
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  refine ⟨x, hx0, ?_⟩
  rw [ordD, hx, WithZero.log_exp, neg_neg]

/-- A fixed element of order `1` of `D`, a uniformizer of its valuation ring. -/
def uniformizer : D := Classical.choose (exists_ordD_eq_one K D)

theorem uniformizer_ne_zero : uniformizer K D ≠ 0 :=
  (Classical.choose_spec (exists_ordD_eq_one K D)).1

theorem ordD_uniformizer : ordD K D (uniformizer K D) = 1 :=
  (Classical.choose_spec (exists_ordD_eq_one K D)).2

variable {K D}

/-- The integer powers of the uniformizer have the expected order. -/
theorem ordD_uniformizer_zpow (k : ℤ) : ordD K D (uniformizer K D ^ k) = k := by
  have h0 := uniformizer_ne_zero K D
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, ordD_one]
  | succ k ih =>
    rw [zpow_add_one₀ h0, ordD_mul (zpow_ne_zero _ h0) h0, ih, ordD_uniformizer]
  | pred k ih =>
    rw [zpow_sub_one₀ h0, ordD_mul (zpow_ne_zero _ h0) (inv_ne_zero h0), ih, ordD_inv h0,
      ordD_uniformizer]
    ring

/-- Left multiplication by `ϖ ^ k` shifts the lattices by `k`. -/
theorem uniformizer_zpow_mul_mem_lattice_iff (k j : ℤ) (x : D) :
    uniformizer K D ^ k * x ∈ lattice K D (j + k) ↔ x ∈ lattice K D j := by
  have h0 := zpow_ne_zero k (uniformizer_ne_zero K D)
  by_cases hx : x = 0
  · simp [hx, (lattice K D _).zero_mem]
  rw [mem_lattice_iff_of_ne_zero (mul_ne_zero h0 hx), mem_lattice_iff_of_ne_zero hx,
    ordD_mul h0 hx, ordD_uniformizer_zpow]
  omega

/-- Right multiplication by `ϖ ^ k` shifts the lattices by `k`. -/
theorem mul_uniformizer_zpow_mem_lattice_iff (k j : ℤ) (x : D) :
    x * uniformizer K D ^ k ∈ lattice K D (j + k) ↔ x ∈ lattice K D j := by
  have h0 := zpow_ne_zero k (uniformizer_ne_zero K D)
  by_cases hx : x = 0
  · simp [hx, (lattice K D _).zero_mem]
  rw [mem_lattice_iff_of_ne_zero (mul_ne_zero hx h0), mem_lattice_iff_of_ne_zero hx,
    ordD_mul hx h0, ordD_uniformizer_zpow]
  omega

/-- The lattice of index `1` is the maximal ideal `{x | v x < 1}`. -/
theorem mem_lattice_one_iff_lt_one {x : D} :
    x ∈ lattice K D 1 ↔ localReducedNormValuation K D x < 1 := by
  by_cases hx : x = 0
  · simp [hx, (lattice K D _).zero_mem]
  rw [mem_lattice_iff_of_ne_zero hx, ← not_le, ← map_one (localReducedNormValuation K D),
    ← localReducedNormIntValuation_le_iff, map_one, localReducedNormIntValuation_eq_exp hx,
    ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

end Langlands.CentralDivision
