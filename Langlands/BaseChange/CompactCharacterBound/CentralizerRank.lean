import Langlands.BaseChange.CompactCharacterBound.CharpolyFitting
import Langlands.BaseChange.TwistedCharacter.SemisimpleSlice
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! # The rank of the centralizer of a semisimple unit -/

noncomputable section

namespace Langlands.BaseChange.CompactCharacterBound

open _root_.Polynomial Module HarmonicAnalysis.UnitConjugation

section Generic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If `det a ≠ 0`, then over an infinite field `det (a + t b) ≠ 0` for some `t ≠ 0`: the
determinant is a polynomial in `t` with nonzero constant term `det a`. -/
theorem exists_ne_zero_det_add_smul_ne_zero [Infinite K] (a b : Module.End K V)
    (ha : LinearMap.det a ≠ 0) : ∃ t : K, t ≠ 0 ∧ LinearMap.det (a + t • b) ≠ 0 := by
  classical
  let B := Module.finBasis K V
  let M₀ := LinearMap.toMatrix B B a
  let M₁ := LinearMap.toMatrix B B b
  let P : K[X] := Matrix.det ((X : K[X]) • M₁.map C + M₀.map C)
  have hP0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_det_X_add_C_zero, LinearMap.det_toMatrix]
    exact ha
  have hP : P ≠ 0 := fun h => hP0 (by rw [h, coeff_zero])
  have heval (t : K) : P.eval t = LinearMap.det (a + t • b) := by
    rw [← LinearMap.det_toMatrix B, map_add, map_smul, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [M₀, M₁, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
    ring
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 P.roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, mem_roots hP, IsRoot.def] at ht
  exact ⟨t, ht.1, by rw [← heval]; exact ht.2⟩

end Generic

section Fixed

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- For a semisimple algebra automorphism `α`, the fixed subalgebra and the range of `1 - α`
are complementary subspaces. -/
theorem isCompl_adjointFixedAlgebra_range (α : A ≃ₐ[F] A)
    (hα : Module.End.IsSemisimple α.toLinearMap) :
    IsCompl (adjointFixedAlgebra α).toSubmodule
      (LinearMap.range (LinearMap.id - α.toLinearMap)) := by
  let m := (adjointFixedAlgebra α).toSubmodule
  have hm : m ∈ Module.End.invtSubmodule α.toLinearMap := by
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    change α x = x at hx
    change α x ∈ m
    rwa [hx]
  obtain ⟨q, hq, hmq⟩ := Module.End.isSemisimple_iff.mp hα m hm
  have hq' : ∀ x ∈ q, α.toLinearMap x ∈ q :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem α.toLinearMap).mp hq
  let a : Module.End F q := LinearMap.id - α.toLinearMap.restrict hq'
  have ha : Function.Injective a := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxa : x.val - α x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hxm : x.val ∈ m := (sub_eq_zero.mp hxa).symm
    exact Subtype.ext (Submodule.disjoint_def.mp hmq.disjoint x.val hxm x.prop)
  have hsurj : Function.Surjective a := LinearMap.injective_iff_surjective.mp ha
  have hqr : q = LinearMap.range (LinearMap.id - α.toLinearMap) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
      exact ⟨y.val, congrArg Subtype.val hy⟩
    · rintro x ⟨y, rfl⟩
      obtain ⟨⟨y₁, y₂⟩, hy⟩ := (m.prodEquivOfIsCompl q hmq).surjective y
      change (y₁ : A) + (y₂ : A) = y at hy
      have hy₁ : (LinearMap.id - α.toLinearMap : Module.End F A) y₁.val = 0 :=
        sub_eq_zero.mpr (show α y₁.val = y₁.val from y₁.prop).symm
      rw [← hy, map_add, hy₁, zero_add]
      exact (a y₂).prop
  rw [← hqr]
  exact hmq

omit [FiniteDimensional F A] in
/-- The commutator with an `α`-fixed element preserves the fixed subalgebra and the range of
`1 - α`. -/
theorem adjointEndomorphism_mapsTo_fixed (α : A ≃ₐ[F] A) {X : A} (hX : α X = X) :
    (∀ Y ∈ (adjointFixedAlgebra α).toSubmodule,
        adjointEndomorphism F X Y ∈ (adjointFixedAlgebra α).toSubmodule) ∧
      ∀ Y ∈ LinearMap.range (LinearMap.id - α.toLinearMap),
        adjointEndomorphism F X Y ∈ LinearMap.range (LinearMap.id - α.toLinearMap) := by
  constructor
  · intro Y hY
    change α Y = Y at hY
    change α (X * Y - Y * X) = X * Y - Y * X
    rw [map_sub, map_mul, map_mul, hX, hY]
  · rintro Y ⟨W, rfl⟩
    refine ⟨adjointEndomorphism F X W, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
      adjointEndomorphism_apply, map_sub, map_mul, hX]
    abel

/-- **Rank of a semisimple centralizer.** Let `α` be conjugation by a unit `s` of a
finite-dimensional algebra `A` over an infinite field, and let `α` be semisimple. For every `Z`
in the centralizer `A^α` of `s`, the multiplicity of the eigenvalue `0` of `ad Z` on `A^α` is at
least the rank of `A`. Indeed, for suitable `t ≠ 0` the element `X = t⁻¹ s + Z` of `A^α` acts
on `A^α` as `ad Z` and invertibly on the complement `(1 - α) A`. -/
theorem lieAlgebraRank_le_natTrailingDegree_charpoly_fixed [Infinite F] (s : Aˣ)
    (α : A ≃ₐ[F] A) (hα : ∀ X, α X = (s : A) * X * ((s⁻¹ : Aˣ) : A))
    (hss : Module.End.IsSemisimple α.toLinearMap) (Z : adjointFixedAlgebra α) :
    lieAlgebraRank F A ≤ (LinearMap.charpoly (adjointEndomorphism F Z)).natTrailingDegree := by
  have hc := isCompl_adjointFixedAlgebra_range α hss
  have hs : α s = s := by rw [hα, Units.mul_inv_cancel_right]
  have hZ : α Z = Z := Z.prop
  have hcomm (Y : A) (hY : α Y = Y) : (s : A) * Y = Y * s := by
    rw [hα] at hY
    calc (s : A) * Y = (s : A) * Y * ((s⁻¹ : Aˣ) : A) * s := by
          rw [mul_assoc _ _ (s : A), Units.inv_mul, mul_one]
      _ = Y * s := by rw [hY]
  obtain ⟨-, hsq⟩ := adjointEndomorphism_mapsTo_fixed (F := F) α hs
  obtain ⟨-, hZq⟩ := adjointEndomorphism_mapsTo_fixed (F := F) α hZ
  let a := (adjointEndomorphism F (s : A)).restrict hsq
  let b := (adjointEndomorphism F (Z : A)).restrict hZq
  have ha : LinearMap.det a ≠ 0 := by
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, Submodule.eq_bot_iff]
    intro x hx
    have h1 : (s : A) * x - x * s = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hxm : (x : A) ∈ (adjointFixedAlgebra α).toSubmodule := by
      change α x = x
      rw [hα, sub_eq_zero.mp h1, mul_assoc, Units.mul_inv, mul_one]
    exact Subtype.ext (Submodule.disjoint_def.mp hc.disjoint _ hxm x.prop)
  obtain ⟨t, ht0, ht⟩ := exists_ne_zero_det_add_smul_ne_zero a b ha
  let X : A := t⁻¹ • (s : A) + Z
  have hX : α X = X := by
    simp only [X, map_add, map_smul, hs, hZ]
  obtain ⟨hXm, hXq⟩ := adjointEndomorphism_mapsTo_fixed (F := F) α hX
  have hsplit := charpoly_eq_mul_restrict hc (adjointEndomorphism F X) hXm hXq
  have hS : (adjointEndomorphism F X).restrict hXm = adjointEndomorphism F Z := by
    refine LinearMap.ext fun Y => Subtype.ext ?_
    have hY : (s : A) * Y = Y * s := hcomm Y Y.prop
    change X * Y - Y * X = (Z : A) * Y - Y * Z
    simp only [X, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hY]
    abel
  have hQ : (adjointEndomorphism F X).restrict hXq = t⁻¹ • (a + t • b) := by
    refine LinearMap.ext fun Y => Subtype.ext ?_
    change X * Y - Y * X = t⁻¹ • (((s : A) * Y - Y * s) + t • ((Z : A) * Y - Y * Z))
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    simp only [X, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hdet : ((adjointEndomorphism F X).restrict hXq).charpoly.coeff 0 ≠ 0 := by
    rw [charpoly_coeff_zero_eq_sign_det, hQ, LinearMap.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht0)) ht)
  have hP : (adjointEndomorphism F (Z : adjointFixedAlgebra α)).charpoly ≠ 0 :=
    (LinearMap.charpoly_monic _).ne_zero
  have hQne : ((adjointEndomorphism F X).restrict hXq).charpoly ≠ 0 :=
    (LinearMap.charpoly_monic _).ne_zero
  have htr : (adjointEndomorphism F X).charpoly.natTrailingDegree =
      (adjointEndomorphism F (Z : adjointFixedAlgebra α)).charpoly.natTrailingDegree := by
    rw [hsplit, hS, natTrailingDegree_mul hP hQne,
      natTrailingDegree_eq_zero.mpr (Or.inr hdet), add_zero]
  rw [← htr]
  exact lieAlgebraRank_le F X

/-- The rank of the centralizer of a semisimple unit is at least the rank of `A`. -/
theorem lieAlgebraRank_le_lieAlgebraRank_fixed [Infinite F] (s : Aˣ) (α : A ≃ₐ[F] A)
    (hα : ∀ X, α X = (s : A) * X * ((s⁻¹ : Aˣ) : A))
    (hss : Module.End.IsSemisimple α.toLinearMap) :
    lieAlgebraRank F A ≤ lieAlgebraRank F (adjointFixedAlgebra α) := by
  obtain ⟨Z, hZ⟩ := regularSet_nonempty F (A := adjointFixedAlgebra α)
  rw [← (mem_regularSet_iff F Z).mp hZ]
  exact lieAlgebraRank_le_natTrailingDegree_charpoly_fixed s α hα hss Z

/-- In the degree given by the rank of `A`, the coefficient of `det(t - ad Z)` on the centralizer
`A^α` of a semisimple unit is either Harish-Chandra's `η(Z)` of `A^α` (when the two ranks agree)
or zero. -/
theorem charpoly_coeff_fixed_eq_adjointEta_or_eq_zero [Infinite F] (s : Aˣ) (α : A ≃ₐ[F] A)
    (hα : ∀ X, α X = (s : A) * X * ((s⁻¹ : Aˣ) : A))
    (hss : Module.End.IsSemisimple α.toLinearMap) (Z : adjointFixedAlgebra α) :
    (LinearMap.charpoly (adjointEndomorphism F Z)).coeff (lieAlgebraRank F A) = adjointEta F Z ∨
      (LinearMap.charpoly (adjointEndomorphism F Z)).coeff (lieAlgebraRank F A) = 0 := by
  rcases (lieAlgebraRank_le_lieAlgebraRank_fixed s α hα hss).lt_or_eq with h | h
  · exact Or.inr (coeff_eq_zero_of_lt_natTrailingDegree (h.trans_le (lieAlgebraRank_le F Z)))
  · exact Or.inl (by rw [adjointEta, ← h])

end Fixed

end Langlands.BaseChange.CompactCharacterBound
