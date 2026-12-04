import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.AuxiliaryLocalRigidity
import Langlands.BaseChange.AuxiliaryFiniteFieldResidue

/-!
# Restriction of scalars on integral matrices

Let `E/F` be an extension of nonarchimedean local fields and `b` an `F`-basis of `E` which is
an integral basis: an element of `E` is integral exactly when its coordinates are. Then the
restriction-of-scalars map `M_m(E) → M_{md}(F)` of `restrictionMatrixAlgHom b m` sends a
matrix to an integral matrix exactly when the matrix is integral, and restricts to a ring
homomorphism `M_m(O_E) → M_{md}(O_F)` (`restrictionIntegral`). If a uniformizer of `F` is a
uniformizer of `E`, this homomorphism preserves the multiplicative order of residues. With the
finite-field lemma `isRigidResidue_of_orderOf`, this produces matrices `ζ_H ∈ M_m(O_E)` and
`ζ_G ∈ M_{md}(O_F)`, `ζ_G` the restriction of `ζ_H`, whose residues both satisfy the residue
conditions `IsRigidResidue`. These are the residue conditions chosen for the auxiliary
construction used here; Henniart–Herb, Appendix A.1 (printed p. 185), require only that the
residue of `ζ` generate the residue field of the unramified extension of degree `md`.
-/

noncomputable section

open ValuativeRel

namespace Langlands.BaseChange.ResidueRigidity

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)

/-- An integral basis of `E` over `F`, for the integer rings of the given valuations. -/
structure IsIntegralBasis : Prop where
  mem_iff : ∀ x : E, x ∈ 𝒪[E] ↔ ∀ i, b.repr x i ∈ 𝒪[F]
  algebraMap_mem_iff : ∀ x : F, algebraMap F E x ∈ 𝒪[E] ↔ x ∈ 𝒪[F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem restrictionMatrixAlgHom_apply {m : ℕ} (Y : Matrix (Fin m) (Fin m) E)
    (i j : Fin (m * d)) :
    restrictionMatrixAlgHom b m Y i j =
      Algebra.leftMulMatrix b (Y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 :=
  rfl

variable {b}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem IsIntegralBasis.basis_mem (hb : IsIntegralBasis b) (j : Fin d) : b j ∈ 𝒪[E] := by
  rw [hb.mem_iff]
  intro i
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
/-- The matrix of multiplication by `e` is integral exactly when `e` is. -/
theorem IsIntegralBasis.leftMulMatrix_mem_iff (hb : IsIntegralBasis b) (e : E) :
    (∀ k l, Algebra.leftMulMatrix b e k l ∈ 𝒪[F]) ↔ e ∈ 𝒪[E] := by
  constructor
  · intro h
    have hmul : ∀ l, e * b l ∈ 𝒪[E] := by
      intro l
      rw [hb.mem_iff]
      intro k
      have := h k l
      rwa [Algebra.leftMulMatrix_eq_repr_mul] at this
    have h1 : (1 : E) ∈ 𝒪[E] := Subring.one_mem _
    rw [hb.mem_iff] at h1
    have he : e = ∑ l, algebraMap F E (b.repr 1 l) * (e * b l) := by
      conv_lhs => rw [← mul_one e, ← b.sum_repr (1 : E)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      ring
    rw [he]
    exact Subring.sum_mem _ fun l _ =>
      Subring.mul_mem _ ((hb.algebraMap_mem_iff _).2 (h1 l)) (hmul l)
  · intro he k l
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact (hb.mem_iff _).1 (Subring.mul_mem _ he (hb.basis_mem l)) k

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
/-- The restriction of a matrix is integral exactly when the matrix is. -/
theorem IsIntegralBasis.restriction_mem_iff (hb : IsIntegralBasis b) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) E) :
    (∀ i j, restrictionMatrixAlgHom b m Y i j ∈ 𝒪[F]) ↔ ∀ i j, Y i j ∈ 𝒪[E] := by
  constructor
  · intro h i j
    rw [← hb.leftMulMatrix_mem_iff]
    intro k l
    have := h (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l))
    rwa [restrictionMatrixAlgHom_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  · intro h i j
    rw [restrictionMatrixAlgHom_apply]
    exact (hb.leftMulMatrix_mem_iff _).2 (h _ _) _ _

/-- The restriction of an integral matrix, as an integral matrix. -/
def IsIntegralBasis.restrictionFun (hb : IsIntegralBasis b) (m : ℕ)
    (Y : Matrix (Fin m) (Fin m) 𝒪[E]) : Matrix (Fin (m * d)) (Fin (m * d)) 𝒪[F] :=
  Matrix.of fun i j =>
    ⟨restrictionMatrixAlgHom b m (Y.map 𝒪[E].subtype) i j,
      (hb.restriction_mem_iff _).2 (fun k l => (Y k l).property) i j⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem IsIntegralBasis.restrictionFun_map (hb : IsIntegralBasis b) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) 𝒪[E]) :
    (hb.restrictionFun m Y).map 𝒪[F].subtype =
      restrictionMatrixAlgHom b m (Y.map 𝒪[E].subtype) := by
  ext i j
  rfl

/-- The restriction-of-scalars ring homomorphism on integral matrices. -/
def IsIntegralBasis.restrictionIntegral (hb : IsIntegralBasis b) (m : ℕ) :
    Matrix (Fin m) (Fin m) 𝒪[E] →+* Matrix (Fin (m * d)) (Fin (m * d)) 𝒪[F] where
  toFun := hb.restrictionFun m
  map_one' := by
    apply map_subtype_injective
    change (hb.restrictionFun m 1).map 𝒪[F].subtype = (1 : Matrix _ _ 𝒪[F]).map 𝒪[F].subtype
    rw [hb.restrictionFun_map, Matrix.map_one _ (map_zero _) (map_one _), map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' Y Z := by
    apply map_subtype_injective
    change (hb.restrictionFun m (Y * Z)).map 𝒪[F].subtype =
      (hb.restrictionFun m Y * hb.restrictionFun m Z).map 𝒪[F].subtype
    rw [hb.restrictionFun_map, Matrix.map_mul, map_mul, Matrix.map_mul, hb.restrictionFun_map,
      hb.restrictionFun_map]
  map_zero' := by
    apply map_subtype_injective
    change (hb.restrictionFun m 0).map 𝒪[F].subtype = (0 : Matrix _ _ 𝒪[F]).map 𝒪[F].subtype
    rw [hb.restrictionFun_map, Matrix.map_zero _ (map_zero _), map_zero,
      Matrix.map_zero _ (map_zero _)]
  map_add' Y Z := by
    apply map_subtype_injective
    change (hb.restrictionFun m (Y + Z)).map 𝒪[F].subtype =
      (hb.restrictionFun m Y + hb.restrictionFun m Z).map 𝒪[F].subtype
    rw [hb.restrictionFun_map, Matrix.map_add _ (map_add _), map_add,
      Matrix.map_add _ (map_add _), hb.restrictionFun_map, hb.restrictionFun_map]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
theorem IsIntegralBasis.restrictionIntegral_map (hb : IsIntegralBasis b) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) 𝒪[E]) :
    (hb.restrictionIntegral m Y).map 𝒪[F].subtype =
      restrictionMatrixAlgHom b m (Y.map 𝒪[E].subtype) :=
  hb.restrictionFun_map Y

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] in
/-- Restriction is `O_F`-linear: scaling by the image `c'` of `c ∈ O_F` becomes scaling by
`c`. -/
theorem IsIntegralBasis.restrictionIntegral_smul (hb : IsIntegralBasis b) {m : ℕ}
    {c : 𝒪[F]} {c' : 𝒪[E]} (hc : (c' : E) = algebraMap F E c)
    (Y : Matrix (Fin m) (Fin m) 𝒪[E]) :
    hb.restrictionIntegral m (c' • Y) = c • hb.restrictionIntegral m Y := by
  apply map_subtype_injective
  change (hb.restrictionIntegral m (c' • Y)).map 𝒪[F].subtype =
    (c • hb.restrictionIntegral m Y).map 𝒪[F].subtype
  have h1 : (c' • Y).map 𝒪[E].subtype = (c : F) • Y.map 𝒪[E].subtype := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      Algebra.smul_def (c : F), ← hc]
    rfl
  have h2 : (c • hb.restrictionIntegral m Y).map 𝒪[F].subtype =
      (c : F) • (hb.restrictionIntegral m Y).map 𝒪[F].subtype := by
    ext i j
    simp
  rw [hb.restrictionIntegral_map, h1, map_smul, h2, hb.restrictionIntegral_map]

section Residue

variable (hb : IsIntegralBasis b) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[E]}
  (hϖ' : Irreducible ϖ') (hϖϖ : (ϖ' : E) = algebraMap F E ϖ)
include hb hϖ hϖ' hϖϖ

/-- An integral matrix has zero residue exactly when its restriction has zero residue, when a
uniformizer of `F` is a uniformizer of `E`. -/
theorem IsIntegralBasis.map_residue_restrictionIntegral_eq_zero_iff {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) 𝒪[E]) :
    (hb.restrictionIntegral m Z).map (IsLocalRing.residue 𝒪[F]) = 0 ↔
      Z.map (IsLocalRing.residue 𝒪[E]) = 0 := by
  have hRF := residueData_of_irreducible hϖ
  have hRE := residueData_of_irreducible hϖ'
  have hrϖ' : IsLocalRing.residue 𝒪[E] ϖ' = 0 := (hRE.map_eq_zero_iff ϖ').2 dvd_rfl
  have hrϖ : IsLocalRing.residue 𝒪[F] ϖ = 0 := (hRF.map_eq_zero_iff ϖ).2 dvd_rfl
  constructor
  · intro h
    obtain ⟨W, hW⟩ := exists_eq_smul_of_map_eq_zero hRF h
    have hϖ0 : (ϖ : F) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
    set Y : Matrix (Fin m) (Fin m) E := (ϖ : F)⁻¹ • Z.map 𝒪[E].subtype with hYdef
    have hY : restrictionMatrixAlgHom b m Y = W.map 𝒪[F].subtype := by
      have h1 : (hb.restrictionIntegral m Z).map 𝒪[F].subtype = (ϖ • W).map 𝒪[F].subtype :=
        congrArg (fun X => X.map 𝒪[F].subtype) hW
      rw [hb.restrictionIntegral_map] at h1
      have h2 : (ϖ • W).map 𝒪[F].subtype = (ϖ : F) • W.map 𝒪[F].subtype := by
        ext i j
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply]
        rfl
      rw [hYdef, map_smul, h1, h2, smul_smul, inv_mul_cancel₀ hϖ0, one_smul]
    have hYint : ∀ i j, Y i j ∈ 𝒪[E] :=
      (hb.restriction_mem_iff Y).1 (fun i j => by rw [hY]; exact (W i j).2)
    set Y' : Matrix (Fin m) (Fin m) 𝒪[E] := Matrix.of fun i j => ⟨Y i j, hYint i j⟩
    have hZ : Z = ϖ' • Y' := by
      apply map_subtype_injective
      ext i j
      change (Z i j : E) = (ϖ' : E) * Y i j
      rw [hYdef, Matrix.smul_apply, Matrix.map_apply, Algebra.smul_def, hϖϖ, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hϖ0, map_one, one_mul]
      rfl
    rw [hZ]
    ext i j
    simp [hrϖ']
  · intro h
    obtain ⟨B, rfl⟩ := exists_eq_smul_of_map_eq_zero hRE h
    rw [hb.restrictionIntegral_smul hϖϖ]
    ext i j
    simp [hrϖ]

/-- Restriction preserves the multiplicative order of residues. -/
theorem IsIntegralBasis.orderOf_map_residue_restrictionIntegral {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) 𝒪[E]) :
    orderOf ((hb.restrictionIntegral m Z).map (IsLocalRing.residue 𝒪[F])) =
      orderOf (Z.map (IsLocalRing.residue 𝒪[E])) := by
  rw [orderOf_eq_orderOf_iff]
  intro j
  set rF := (IsLocalRing.residue 𝒪[F]).mapMatrix (m := Fin (m * d))
  set rE := (IsLocalRing.residue 𝒪[E]).mapMatrix (m := Fin m)
  change (rF (hb.restrictionIntegral m Z)) ^ j = 1 ↔ (rE Z) ^ j = 1
  have e1 : (rF (hb.restrictionIntegral m Z)) ^ j = 1 ↔
      rF (hb.restrictionIntegral m (Z ^ j - 1)) = 0 := by
    rw [map_sub, map_pow, map_one, map_sub, map_pow, map_one, sub_eq_zero]
  have e2 : (rE Z) ^ j = 1 ↔ rE (Z ^ j - 1) = 0 := by
    rw [map_sub, map_pow, map_one, sub_eq_zero]
  rw [e1, e2]
  exact hb.map_residue_restrictionIntegral_eq_zero_iff hϖ hϖ' hϖϖ _

/-- **Residue generators on both sides.** If the residue field of `E` has `q_F ^ d`
elements, there is `ζ ∈ M_m(O_E)` such that the residues of `ζ` and of its restriction both
satisfy the residue conditions of `IsRigidResidue`. -/
theorem IsIntegralBasis.exists_rigid_pair [Fintype (IsLocalRing.ResidueField 𝒪[E])]
    [Fintype (IsLocalRing.ResidueField 𝒪[F])] {m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hcard : Fintype.card (IsLocalRing.ResidueField 𝒪[E]) =
      Fintype.card (IsLocalRing.ResidueField 𝒪[F]) ^ d) :
    ∃ ζ : Matrix (Fin m) (Fin m) 𝒪[E],
      IsRigidResidue (ζ.map (IsLocalRing.residue 𝒪[E]))
        (Fintype.card (IsLocalRing.ResidueField 𝒪[E]) - 1)
        (Fintype.card (IsLocalRing.ResidueField 𝒪[E]) ^ m - 1) ∧
      IsRigidResidue ((hb.restrictionIntegral m ζ).map (IsLocalRing.residue 𝒪[F]))
        (Fintype.card (IsLocalRing.ResidueField 𝒪[F]) - 1)
        (Fintype.card (IsLocalRing.ResidueField 𝒪[F]) ^ (m * d) - 1) ∧
      orderOf ((hb.restrictionIntegral m ζ).map (IsLocalRing.residue 𝒪[F])) =
        Fintype.card (IsLocalRing.ResidueField 𝒪[F]) ^ (m * d) - 1 := by
  obtain ⟨A, hA⟩ := exists_matrix_orderOf (IsLocalRing.ResidueField 𝒪[E]) hm
  set ζ : Matrix (Fin m) (Fin m) 𝒪[E] :=
    A.map (Function.surjInv IsLocalRing.residue_surjective)
  have hζ : ζ.map (IsLocalRing.residue 𝒪[E]) = A := by
    ext i j
    exact Function.surjInv_eq IsLocalRing.residue_surjective (A i j)
  have hord := hb.orderOf_map_residue_restrictionIntegral hϖ hϖ' hϖϖ ζ
  rw [hζ, hA, hcard, ← pow_mul, mul_comm d m] at hord
  refine ⟨ζ, ?_, ?_, hord⟩
  · rw [hζ]
    have := isRigidResidue_of_orderOf (k := IsLocalRing.ResidueField 𝒪[E]) (n := Fin m)
      (A := A) (by simpa using hm) (by rw [Fintype.card_fin]; exact hA)
    rwa [Fintype.card_fin] at this
  · have := isRigidResidue_of_orderOf (k := IsLocalRing.ResidueField 𝒪[F]) (n := Fin (m * d))
      (A := (hb.restrictionIntegral m ζ).map (IsLocalRing.residue 𝒪[F]))
      (by simpa using Nat.mul_pos hm hd) (by rw [Fintype.card_fin]; exact hord)
    rwa [Fintype.card_fin] at this

end Residue

end Langlands.BaseChange.ResidueRigidity
