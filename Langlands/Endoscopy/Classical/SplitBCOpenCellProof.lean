import Langlands.Endoscopy.Classical.SplitBCOpenCellStatement
import Langlands.Endoscopy.Classical.SplitBCWhittakerProof
import Langlands.Endoscopy.GenericIntertwining.CellCriteria
import Langlands.Group.GL.BlockIwahoriBasis
import Langlands.Representation.Aubert.GeneralLinearSpecialization
import Langlands.Representation.Twist.ContinuousCharacterProof

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open GeneralLinear SelfDualBlocks GenericIntertwining _root_.Topology
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {b : Family} {n : ℕ}

attribute [local instance] padic_charZero

theorem isClosed_standardParabolic (c : EvenOrthogonal.Cuts n) :
    IsClosed ((standardParabolic (b := b) F c).P : Set (points b n F.Carrier)) :=
  ((shape (cutLabel b c)).isClosed_parabolic F.Carrier).preimage continuous_subtype_val

theorem closedStatement : ClosedStatement.{u} := fun F _ _ c =>
  ⟨isClosed_standardParabolic F c, (standardParabolic F c).closed⟩

theorem continuous_standardParabolic_projection (c : EvenOrthogonal.Cuts n) :
    Continuous (standardParabolic (b := b) F c).split.projection := by
  refine CellCriteria.continuous_projection_comap
    (shape (cutLabel b c)).generalSemidirectDecomposition (isFormGroup c).factorClosed_levi ?_
  have h : (fun g : (shape (cutLabel b c)).parabolic F.Carrier =>
      (((shape (cutLabel b c)).generalSemidirectDecomposition.projection g :
        (shape (cutLabel b c)).leviSubgroup F.Carrier) : GeneralLinear (size b n) F.Carrier)) =
      fun g => (shape (cutLabel b c)).leviEmbedding F.Carrier
        ((shape (cutLabel b c)).leviProjection F.Carrier g) := by
    funext g
    rw [BlockShape.generalSemidirectDecomposition_projection]
    rfl
  rw [h]
  exact ((shape (cutLabel b c)).leviEmbeddingContinuous F.Carrier).continuous.comp
    ((shape (cutLabel b c)).leviProjectionContinuous F.Carrier).continuous

theorem projectionStatement : ProjectionStatement.{u} := fun F _ _ c =>
  continuous_standardParabolic_projection F c

theorem whittakerKernelStatement : WhittakerKernelStatement.{u} := by
  intro p _ F b n c ψ
  set χ := (whittaker b n ψ.complex).comp (Subgroup.inclusion (jacquetCell (b := b) F c).le)
  have hval : ∀ a, ((χ a : ℂˣ) : ℂ) = ψ.complex (∑ i : Fin n,
      (((a : points b n F.Carrier) : GeneralLinear (size b n) F.Carrier) :
        Matrix (Index b n) (Index b n) F.Carrier) (row b i) (nextCol b i)) :=
    fun a => whittaker_val b ψ.complex _
  have hcont : Continuous χ := by
    refine Units.isEmbedding_val₀.continuous_iff.mpr ?_
    have hfun : (Units.val ∘ fun a => χ a) = fun a : (jacquetCell (b := b) F c).domain =>
        ψ.complex (∑ i : Fin n,
        (((a : points b n F.Carrier) : GeneralLinear (size b n) F.Carrier) :
          Matrix (Index b n) (Index b n) F.Carrier) (row b i) (nextCol b i)) :=
      funext hval
    rw [hfun]
    refine ψ.continuous_complex.comp (continuous_finsetSum _ fun i _ => ?_)
    exact (Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem _ _
  exact isOpen_ker_of_continuous_complex_character χ hcont

/-- Arbitrarily small open subgroups of `GL_N(F)` are products of their parts in the
standard parabolic subgroup and in the opposite radical. -/
theorem exists_parabolic_mul_opposite (c : EvenOrthogonal.Cuts n) :
    ∀ U ∈ 𝓝 (1 : GeneralLinear (size b n) F.Carrier),
      ∃ K : Subgroup (GeneralLinear (size b n) F.Carrier),
        IsOpen (K : Set (GeneralLinear (size b n) F.Carrier)) ∧
        (K : Set (GeneralLinear (size b n) F.Carrier)) ⊆ U ∧
        ∀ k ∈ K, ∃ a ∈ (shape (cutLabel b c)).parabolic F.Carrier,
          ∃ v ∈ (shape (cutLabel b c)).oppositeUnipotentSubgroup F.Carrier,
            a ∈ K ∧ v ∈ K ∧ k = a * v := by
  intro U hU
  obtain ⟨K, -, hKU, hK⟩ :=
    (shape (cutLabel b c)).exists_compactOpenSubgroup_hasBlockIwahoriFactorization
      F.canonicalTopologicalData hU
  refine ⟨K.toSubgroup, K.isOpen, hKU, fun k hk => ?_⟩
  obtain ⟨⟨x, y, z⟩, hxyz⟩ := hK.1.2 ⟨k⁻¹, K.toSubgroup.inv_mem hk⟩
  have he : k⁻¹ = x.val * y.val * z.val := by
    have := congrArg Subtype.val hxyz
    simpa using this.symm
  refine ⟨z.val⁻¹ * y.val⁻¹, ?_, x.val⁻¹, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _
      (Subgroup.inv_mem _ ((shape (cutLabel b c)).unipotentSubgroup_le_parabolic F.Carrier z.2.2))
      (Subgroup.inv_mem _ ((shape (cutLabel b c)).leviSubgroup_le_parabolic F.Carrier y.2.2))
  · exact Subgroup.inv_mem _ x.2.2
  · exact K.toSubgroup.mul_mem (K.toSubgroup.inv_mem z.2.1) (K.toSubgroup.inv_mem y.2.1)
  · exact K.toSubgroup.inv_mem x.2.1
  · calc k = (k⁻¹)⁻¹ := (inv_inv k).symm
      _ = z.val⁻¹ * y.val⁻¹ * x.val⁻¹ := by rw [he]; group

/-- The big cell: multiplication `P × N̄ → G` is an open embedding. -/
theorem isOpenEmbedding_parabolic_mul_opposite (c : EvenOrthogonal.Cuts n) :
    IsOpenEmbedding (fun q : (standardParabolic (b := b) F c).P × (jacquetCell (b := b) F c).opp =>
      (q.1 : points b n F.Carrier) * (q.2 : points b n F.Carrier)) :=
  CellCriteria.isOpenEmbedding_mul_comap
    (parabolic_inf_oppositeUnipotentSubgroup F.Carrier (cutLabel_monotone c))
    (isFormGroup c).factorClosed_cell (exists_parabolic_mul_opposite F c)

theorem openCellStatement : OpenCellStatement.{u} := fun F _ _ c =>
  CellCriteria.isOpenEmbedding_conj_cell _ (jacquetCell F c).mem_domain
    (isOpenEmbedding_parabolic_mul_opposite F c)

section Integral

variable {R : Type*} [Field R] {N : ℕ}

/-- Conjugation by a diagonal matrix scales the entries. -/
theorem diagonal_conj_apply (d : Fin N → Rˣ) (g : GeneralLinear N R) (x y : Fin N) :
    (((monomial (Equiv.refl _) d)⁻¹ * g * monomial (Equiv.refl _) d : GeneralLinear N R) :
      Matrix (Fin N) (Fin N) R) x y =
        (((d x)⁻¹ : Rˣ) : R) * (g : Matrix (Fin N) (Fin N) R) x y * d y := by
  have h1 : (((monomial (Equiv.refl (Fin N)) d)⁻¹ : GeneralLinear N R) :
      Matrix (Fin N) (Fin N) R) = Matrix.diagonal fun y => (((d y)⁻¹ : Rˣ) : R) := by
    ext x y
    rw [monomial_inv_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  have h2 : ((monomial (Equiv.refl (Fin N)) d : GeneralLinear N R) :
      Matrix (Fin N) (Fin N) R) = Matrix.diagonal fun y => (d y : R) := by
    ext x y
    rw [monomial_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  rw [Units.val_mul, Units.val_mul, h1, h2, Matrix.mul_diagonal, Matrix.diagonal_mul]

end Integral

section LongIntegral

variable {K : Type*} [Field K] [NeZero (2 : K)]

theorem scale_of_cutLabel_neg {c : EvenOrthogonal.Cuts n} {x : Index b n}
    (h : cutLabel b c x < 0) :
    (if n < (x : ℕ) then pinScale b K else 1) = 1 :=
  ite_eq_right (not_lt.mpr (lt_of_cutLabel_neg h).le)

theorem scale_of_cutLabel_pos {c : EvenOrthogonal.Cuts n} {x : Index b n}
    (h : 0 < cutLabel b c x) :
    (if n < (x : ℕ) then pinScale b K else 1) = pinScale b K := by
  cases b with
  | sp => simp [pinScale]
  | oddSO =>
    rw [ite_eq_left]
    have h₁ := (rev_lt_last_of_cutLabel_pos h).trans_le (last_le c)
    have h₂ := Fin.val_rev x
    have h₃ : size Family.oddSO n = 2 * n + 1 := rfl
    omega

omit [NeZero (2 : K)] in
theorem pinSign_eq_or : pinSign b K = 1 ∨ pinSign b K = -1 := by
  unfold pinSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- After rescaling by `latticeScale`, each coefficient of `long` is a sign. -/
theorem scaled_longCoeff_eq_or (c : EvenOrthogonal.Cuts n) (y : Index b n) :
    (if n < (longPermOf b c y : ℕ) then pinScale b K else 1)⁻¹ * longCoeff b K c y *
        (if n < (y : ℕ) then pinScale b K else 1) = 1 ∨
      (if n < (longPermOf b c y : ℕ) then pinScale b K else 1)⁻¹ * longCoeff b K c y *
        (if n < (y : ℕ) then pinScale b K else 1) = -1 := by
  have hσ := lab_longPerm (cutLabel_monotone c) (cutLabel_isSelfDual c) y
  rcases lt_trichotomy (cutLabel b c y) 0 with hy | hy | hy
  · have hσy : 0 < cutLabel b c (longPermOf b c y) := by rw [hσ]; omega
    have hc : longCoeff b K c y =
        (-1) ^ (n + y - blockStart (cutLabel b c) y) * pinScale b K := by
      rw [longCoeff, ite_eq_left hy]
    rw [scale_of_cutLabel_pos hσy, scale_of_cutLabel_neg hy, hc, mul_one, mul_comm, mul_assoc,
      mul_inv_cancel, mul_one]
    exact neg_one_pow_eq_or _ _
  · have hfix : longPermOf b c y = y :=
      (longPerm_eq_self_iff (cutLabel_monotone c) (cutLabel_isSelfDual c) y).mpr hy
    have hc : longCoeff b K c y =
        (-1) ^ (Finset.univ.filter fun x => cutLabel b c x < 0).card := by
      rw [longCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hfix, hc, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    exact neg_one_pow_eq_or _ _
  · have hσy : cutLabel b c (longPermOf b c y) < 0 := by rw [hσ]; omega
    have hc : longCoeff b K c y = pinSign b K *
        (-1) ^ (n + y + size b n + blockStart (cutLabel b c) y.rev) * (pinScale b K)⁻¹ := by
      rw [longCoeff, ite_eq_right (by omega), ite_eq_left hy]
    rw [scale_of_cutLabel_neg hσy, scale_of_cutLabel_pos hy, hc, inv_one, one_mul, mul_assoc,
      inv_mul_cancel, mul_one]
    rcases pinSign_eq_or (b := b) (K := K) with hs | hs <;>
      rcases neg_one_pow_eq_or Kˣ (n + y + size b n + blockStart (cutLabel b c) y.rev) with
        hk | hk <;> simp [hs, hk]

end LongIntegral

theorem isOpen_integralModel (b : Family) (n : ℕ) :
    IsOpen (integralModel F b n : Set (points b n F.Carrier)) := by
  have hO : IsOpen ((ValuativeRel.valuation F.Carrier).integer : Set F.Carrier) :=
    (ValuativeRel.valuation F.Carrier).isOpen_integer
  have hI := GeneralLinearGroup.isOpen_integralSubgroup (Index b n) _ hO
  have hc : Continuous fun g : GeneralLinear (size b n) F.Carrier =>
      (MulAut.conj (latticeScale b F.Carrier : GeneralLinear (size b n) F.Carrier)⁻¹).toMonoidHom
        g := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    fun_prop
  exact (hI.preimage hc).preimage continuous_subtype_val

theorem isCompact_integralModel (b : Family) (n : ℕ) :
    IsCompact (integralModel F b n : Set (points b n F.Carrier)) := by
  have hO : IsCompact ((ValuativeRel.valuation F.Carrier).integer : Set F.Carrier) :=
    IsNonarchimedeanLocalField.isCompact_closedBall F.Carrier 1
  have hI := GeneralLinearGroup.isCompact_integralSubgroup (Index b n) _ hO
  set D := (latticeScale b F.Carrier : GeneralLinear (size b n) F.Carrier)
  let e : GeneralLinear (size b n) F.Carrier ≃ₜ GeneralLinear (size b n) F.Carrier :=
    (Homeomorph.mulLeft D⁻¹).trans (Homeomorph.mulRight D)
  have he : IsCompact (e ⁻¹' (GeneralLinearGroup.integralSubgroup (Index b n)
      (ValuativeRel.valuation F.Carrier).integer : Set (GeneralLinear (size b n) F.Carrier))) :=
    e.isCompact_preimage.mpr hI
  have hset : (fun g : GeneralLinear (size b n) F.Carrier =>
      (MulAut.conj D⁻¹).toMonoidHom g) ⁻¹'
        (GeneralLinearGroup.integralSubgroup (Index b n)
          (ValuativeRel.valuation F.Carrier).integer : Set (GeneralLinear (size b n) F.Carrier)) =
      e ⁻¹' (GeneralLinearGroup.integralSubgroup (Index b n)
        (ValuativeRel.valuation F.Carrier).integer : Set (GeneralLinear (size b n) F.Carrier)) := by
    ext g
    simp [e]
  have h2 := hset ▸ he
  exact (isClosed_points F b n).isClosedEmbedding_subtypeVal.isCompact_preimage h2

theorem long_mem_integralModel (b : Family) (n : ℕ) (c : EvenOrthogonal.Cuts n) :
    (jacquetCell (b := b) F c).long ∈ integralModel F b n := by
  set D := (latticeScale b F.Carrier : GeneralLinear (size b n) F.Carrier)
  set O := (ValuativeRel.valuation F.Carrier).integer
  have hD : D = monomial (Equiv.refl _)
      (fun y : Index b n => if n < (y : ℕ) then pinScale b F.Carrier else 1) := rfl
  have hsign : ∀ u : F.Carrierˣ, u = 1 ∨ u = -1 → (u : F.Carrier) ∈ O := by
    rintro u (rfl | rfl)
    · exact O.one_mem
    · simp
  show (MulAut.conj D⁻¹) (long b F.Carrier c) ∈
    GeneralLinearGroup.integralSubgroup (Index b n) O
  rw [MulAut.conj_apply, inv_inv, GeneralLinearGroup.mem_integralSubgroup]
  have hinv : (D⁻¹ * long b F.Carrier c * D)⁻¹ = D⁻¹ * (long b F.Carrier c)⁻¹ * D := by group
  rw [hinv, hD]
  constructor
  · intro x y
    rw [diagonal_conj_apply, long, monomial_apply]
    by_cases hxy : x = longPermOf b c y
    · rw [ite_eq_left hxy]
      subst hxy
      have := hsign _ (scaled_longCoeff_eq_or c y)
      convert this using 1
    · rw [ite_eq_right hxy]
      simp
  · intro x y
    rw [diagonal_conj_apply, long, monomial_inv_apply]
    by_cases hxy : y = longPermOf b c x
    · rw [ite_eq_left hxy]
      subst hxy
      have h := scaled_longCoeff_eq_or (K := F.Carrier) c x
      have h' : ((if n < (longPermOf b c x : ℕ) then pinScale b F.Carrier else 1)⁻¹ *
          longCoeff b F.Carrier c x * (if n < (x : ℕ) then pinScale b F.Carrier else 1))⁻¹ = 1 ∨
          ((if n < (longPermOf b c x : ℕ) then pinScale b F.Carrier else 1)⁻¹ *
          longCoeff b F.Carrier c x * (if n < (x : ℕ) then pinScale b F.Carrier else 1))⁻¹ = -1 := by
        rcases h with h | h <;> rw [h] <;> simp
      have := hsign _ h'
      convert this using 1
      push_cast
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    · rw [ite_eq_right hxy]
      simp

theorem integralModelStatement : IntegralModelStatement.{u} := fun F b n =>
  ⟨isCompact_integralModel F b n, isOpen_integralModel F b n, long_mem_integralModel F b n⟩

theorem openCellHypothesesStatement : OpenCellHypothesesStatement.{u} :=
  ⟨closedStatement, openCellStatement, integralModelStatement, whittakerKernelStatement,
    projectionStatement⟩

end Langlands.Endoscopy.SplitBC
