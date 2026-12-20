import Langlands.Endoscopy.Classical.SplitBCLeviProof
import Langlands.Endoscopy.PinnedTwist

/-! # Standard isotropic flags of the quasi-split unitary matrix group

The signed antidiagonal of AGIKMS A.3 realizes the group as the fixed points of
`glTwist`. This permits restriction of both block factorizations of `GL`.
`SplitBC.Family` serves solely to index even and odd coordinate sets.
-/

noncomputable section

namespace Langlands.Endoscopy.QuasiSplitUnitary

open GeneralLinear SelfDualBlocks GenericIntertwining.CellCriteria Shimura.KottwitzDual
  BaseChange SplitBC SplitBC.LeviBlocks
open scoped _root_.Matrix

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) {d : ℕ}

/-- The unitary group of the signed antidiagonal, linear in the first variable. -/
def groupOf (d : ℕ) : Subgroup (GeneralLinear d L) :=
  UnitaryGroup.ofForm σ.toAlgHom (signedAntidiagonal d L)

theorem mem_groupOf (g : GeneralLinear d L) :
    g ∈ groupOf σ d ↔ g.valᵀ * signedAntidiagonal d L * (entrywiseAut σ d g).val =
      signedAntidiagonal d L := Iff.rfl

variable (hσ : σ * σ = 1)

/-- The inverse of the signed antidiagonal is its transpose for either parity. -/
theorem mem_groupOf_iff_fixed (g : GeneralLinear d L) :
    g ∈ groupOf σ d ↔ glTwist σ d hσ g = g := by
  rw [mem_groupOf, glTwist_apply, mul_assoc (signedAntidiagonalUnit d L), eq_comm (a := signedAntidiagonalUnit d L * _),
    ← inv_mul_eq_iff_eq_mul, eq_comm (a := (signedAntidiagonalUnit d L)⁻¹ * g), Units.ext_iff]
  let h := entrywiseAut σ d g
  let J := signedAntidiagonal d L
  change g.valᵀ * J * h.val = J ↔ (h⁻¹).valᵀ * Jᵀ = Jᵀ * g.val
  have aux : g.valᵀ * J * h.val = J ↔ g.valᵀ * J = J * (h⁻¹).val := by
    constructor
    · intro e
      exact calc
        _ = g.valᵀ * J * h.val * (h⁻¹).val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = _ := by rw [e]
    · intro e
      rw [e, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  rw [aux, ← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, eq_comm]

include hσ

/-- The other convention for sesquilinearity gives the same matrix group. -/
theorem mem_groupOf_iff_conjTranspose (g : GeneralLinear d L) :
    g ∈ groupOf σ d ↔ (entrywiseAut σ d g).valᵀ * signedAntidiagonal d L * g.val =
      signedAntidiagonal d L := by
  rw [mem_groupOf]
  have he : (entrywiseAut σ d (entrywiseAut σ d g)).val = g.val := by
    rw [← entrywiseAut_mul_apply, hσ, entrywiseAut_one_apply]
  have hJ : (signedAntidiagonal d L).map σ = signedAntidiagonal d L := by
    ext i j
    simp [signedAntidiagonal, apply_ite σ]
  have hinj : Function.Injective (fun X : Matrix (Fin d) (Fin d) L => X.map σ) := by
    intro A B h
    ext i j
    exact σ.injective (congrFun (congrFun h i) j)
  rw [← hinj.eq_iff]
  change (g.valᵀ * signedAntidiagonal d L * (entrywiseAut σ d g).val).map σ.toRingEquiv.toRingHom =
    (signedAntidiagonal d L).map σ ↔ _
  rw [Matrix.map_mul, Matrix.map_mul]
  change (entrywiseAut σ d g).valᵀ * (signedAntidiagonal d L).map σ *
    (entrywiseAut σ d (entrywiseAut σ d g)).val = _ ↔ _
  rw [he, hJ]

variable {lab : Fin d → ℤ} (hm : Monotone lab) (hr : IsSelfDual lab)

include hm hr

theorem fixedLeviFactors : FactorClosed (groupOf σ d) ((shape lab).leviSubgroup L)
    ((shape lab).unipotentSubgroup L) := by
  refine factorClosed_of_fixed (glTwist σ d hσ).toMonoidHom ⊤
    (fun g => (mem_groupOf_iff_fixed σ hσ g).trans (and_iff_left trivial).symm)
    ?_ ?_ (leviSubgroup_inf_unipotentSubgroup' L hm) le_top
  · intro a ha
    have hi := (mem_leviSubgroup_iff L hm _).mp (inv_mem ha)
    rw [mem_leviSubgroup_iff L hm]
    intro i j hij
    change glTwist σ d hσ a i j = 0
    rw [glTwist_entry, hi j.rev i.rev (by rw [hr, hr]; omega), map_zero, mul_zero]
  · intro a ha
    have hi := (mem_unipotentSubgroup_iff L hm _).mp (inv_mem ha)
    rw [mem_unipotentSubgroup_iff L hm]
    constructor
    · intro i j hij
      change glTwist σ d hσ a i j = 0
      rw [glTwist_entry, hi.1 j.rev i.rev (by rw [hr, hr]; omega), map_zero, mul_zero]
    · intro i j hij
      change glTwist σ d hσ a i j = _
      rw [glTwist_entry, hi.2 j.rev i.rev (by rw [hr, hr, hij]), Matrix.one_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst j
        simp [← mul_pow]
      · simp [h, Ne.symm h]

/-- The semidirect decomposition of the block parabolic restricts to unitary matrices. -/
theorem semidirect : Aubert.General.IsSemidirectDecomposition
    (((shape lab).parabolic L).comap (groupOf σ d).subtype)
    (((shape lab).leviSubgroup L).comap (groupOf σ d).subtype)
    (((shape lab).unipotentSubgroup L).comap (groupOf σ d).subtype) :=
  semidirect_comap (shape lab).generalSemidirectDecomposition (fixedLeviFactors σ hσ hm hr)

/-- In the opposite cell the parabolic and opposite radical also restrict separately. -/
theorem fixedCellFactors : FactorClosed (groupOf σ d) ((shape lab).parabolic L)
    ((shape lab).oppositeUnipotentSubgroup L) := by
  refine factorClosed_of_fixed (glTwist σ d hσ).toMonoidHom ⊤
    (fun g => (mem_groupOf_iff_fixed σ hσ g).trans (and_iff_left trivial).symm)
    ?_ ?_ (parabolic_inf_oppositeUnipotentSubgroup L hm) le_top
  · intro a ha
    have hi := (mem_parabolic_iff L hm _).mp (inv_mem ha)
    rw [mem_parabolic_iff L hm]
    intro i j hij
    change glTwist σ d hσ a i j = 0
    rw [glTwist_entry, hi j.rev i.rev (by rw [hr, hr]; omega), map_zero, mul_zero]
  · intro a ha
    have hi := (mem_oppositeUnipotentSubgroup_iff L hm _).mp (inv_mem ha)
    rw [mem_oppositeUnipotentSubgroup_iff L hm]
    constructor
    · intro i j hij
      change glTwist σ d hσ a i j = 0
      rw [glTwist_entry, hi.1 j.rev i.rev (by rw [hr, hr]; omega), map_zero, mul_zero]
    · intro i j hij
      change glTwist σ d hσ a i j = _
      rw [glTwist_entry, hi.2 j.rev i.rev (by rw [hr, hr, hij]), Matrix.one_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst j
        simp [← mul_pow]
      · simp [h, Ne.symm h]

omit hm hr

variable {b : Family} {n : ℕ}

omit hσ in
/-- Every initial coordinate space up to half the dimension is totally isotropic. -/
theorem flag_isotropic {k : ℕ} (hk : k ≤ n) {x y : Index b n → L}
    (hx : x ∈ flag b n L k) (hy : y ∈ flag b n L k) :
    x ⬝ᵥ (signedAntidiagonal (size b n) L *ᵥ (σ ∘ y)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : k ≤ i.val
  · rw [mem_flag_iff.mp hx i h, zero_mul]
  have hi : k ≤ i.rev.val := by
    have := two_mul_le_size b n
    rw [Fin.val_rev]
    omega
  simp [Matrix.mulVec, dotProduct, signedAntidiagonal, ite_mul, mem_flag_iff.mp hy i.rev hi]

/-- Stabilizing the indicated initial spaces already forces the mirror block zeros. -/
theorem flagStabilizer_iff (c : EvenOrthogonal.Cuts n) (g : groupOf σ (size b n)) :
    g ∈ ((shape (cutLabel b c)).parabolic L).comap (groupOf σ (size b n)).subtype ↔
      ∀ k ∈ c.ends, (flag b n L k).map (Matrix.toLin' g.val.val) = flag b n L k := by
  rw [Subgroup.mem_comap, Subgroup.coe_subtype, mem_parabolic_iff L (cutLabel_monotone c)]
  simp only [flag_map_eq_iff, flag_map_le_iff]
  constructor
  · intro hg k hk
    have hg' := (mem_parabolic_iff L (cutLabel_monotone c) g.val⁻¹).mp
      (inv_mem ((mem_parabolic_iff L (cutLabel_monotone c) g.val).mpr hg))
    exact ⟨fun i j hi hj => hg i j (cutLabel_lt_of_end c hk hi hj),
      fun i j hi hj => hg' i j (cutLabel_lt_of_end c hk hi hj)⟩
  · intro h x y hxy
    by_cases hy : y.val < c.last
    · exact apply_eq_zero_of_flags c (fun k hk => (h k hk).1) hy hxy
    have hy0 := cutLabel_nonneg c (not_lt.mp hy)
    have hxr : x.rev.val < c.last := rev_lt_last_of_cutLabel_pos (by omega)
    have hrev : cutLabel b c x.rev < cutLabel b c y.rev := by
      rw [cutLabel_isSelfDual c x, cutLabel_isSelfDual c y]
      omega
    have key := glTwist_entry σ hσ g.val x y
    rw [(mem_groupOf_iff_fixed σ hσ g.val).mp g.2] at key
    rw [key, apply_eq_zero_of_flags c (fun k hk => (h k hk).2) hxr hrev, map_zero, mul_zero]

end Langlands.Endoscopy.QuasiSplitUnitary
