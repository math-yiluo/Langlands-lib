import Langlands.BaseChange.Unitary.SimilitudeMatrixModel
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent
import Langlands.Group.GL.BlockLeviPart
import Langlands.Group.GL.RankReindex

/-! # Product coordinates for standard similitude Levis -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.GeneralLinear Langlands.Shimura

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace UnramifiedUnitaryDatum

/-- Use the same coefficient fields and involution with the antidiagonal form in rank `k`. -/
def antidiagonalRank {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)
    (k : ℕ) : UnramifiedUnitaryDatum.{u, v} k where
  W := D.W
  bar := D.bar
  bar_involutive := D.bar_involutive
  B := D.B
  localData := D.localData
  c := D.c
  continuous_c := D.continuous_c
  continuous_c_symm := D.continuous_c_symm
  c_involutive := D.c_involutive
  unramified := D.unramified
  J w := permutation k (D.localData w).Integers Fin.revPerm
  J_hermitian w i j := by
    change D.c w
      ((permutation k (D.localData (D.bar w)).Integers Fin.revPerm).val j i :
        D.B (D.bar w)) =
      ((permutation k (D.localData w).Integers Fin.revPerm).val i j : D.B w)
    rw [permutation_entry, permutation_entry]
    have hrev : i.rev = j ↔ j.rev = i := Fin.rev_eq_iff.trans eq_comm
    simp only [Fin.revPerm_apply, hrev]
    split <;> simp_all

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- The antidiagonal similitude model in a new rank, with the same multiplier
and coefficient algebras. -/
def antidiagonalRank (k : ℕ) : SimilitudeModel.{u, v} S k where
  unitary := C.unitary.antidiagonalRank k
  scalar := C.scalar
  scalar_closedEmbedding := C.scalar_closedEmbedding
  fixedCoefficients := C.fixedCoefficients
  standardForm w i j := by
    let w' : C.unitary.W := w
    change ((permutation k (C.unitary.localData w').Integers Fin.revPerm).val i j :
      C.unitary.B w') = _
    rw [permutation_entry]
    have hrev : j.rev = i ↔ i.rev = j := Fin.rev_eq_iff.trans eq_comm
    simp only [Fin.revPerm_apply, hrev]
    split <;> simp_all <;> rfl

variable {F : Type r} [Field F] [TopologicalSpace F]

/-- A field coefficient algebra has one component. -/
theorem subsingleton_coefficientIndex (D : SimilitudeModel.{u, v} F n)
    (hField : IsField D.M) : Subsingleton D.unitary.W := by
  classical
  refine ⟨fun i j => by
    by_contra hij
    let e : D.M := Pi.single i 1
    have he : e ≠ 0 := by
      intro h
      have h' := congrFun h i
      simp [e] at h'
    obtain ⟨x, hx⟩ := hField.mul_inv_cancel he
    have h := congrFun hx j
    simp [e, Pi.single_eq_of_ne (Ne.symm hij)] at h⟩

/-- The single block shape on a field coefficient algebra is invariant under reversal. -/
theorem reverse_blocks_of_field (D : SimilitudeModel.{u, v} F n) (hField : IsField D.M)
    (P : StandardLeviShape D.unitary) (i : D.unitary.W) :
    (P.blocks i).reverse = P.blocks i := by
  let := D.subsingleton_coefficientIndex hField
  simpa only [Subsingleton.elim (D.unitary.bar i) i] using (P.reverseBlocks i).symm

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (E : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n)

/-- Change the matrix rank while retaining the coefficient extension, cyclic
action on the coefficients, and tensor coordinates. -/
def antidiagonalRank (k : ℕ) : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F k where
  base := E.base.antidiagonalRank k
  quadratic := E.quadratic
  extension := E.extension
  degree := E.degree
  generator := E.generator
  cyclic := E.cyclic
  upper := E.upper.antidiagonalRank k
  coefficientExtend := E.coefficientExtend
  componentSource := E.componentSource
  componentExtend := E.componentExtend
  coefficientExtend_apply := E.coefficientExtend_apply
  coefficientExtend_closed := E.coefficientExtend_closed
  coefficientExtend_conj := E.coefficientExtend_conj
  coefficientExtend_scalar := E.coefficientExtend_scalar
  tensorCoordinates := E.tensorCoordinates
  tensorCoordinates_tmul := E.tensorCoordinates_tmul

/-- Scalar extension of a field-coefficient Levi has the same block shape
in every upper coefficient component. -/
theorem upperLeviShape_blocks_of_field (hField : IsField E.base.M)
    (P : StandardLeviShape E.base.unitary) (i : E.base.unitary.W) (j : E.upper.unitary.W) :
    (E.upperLeviShape P).blocks j = P.blocks i := by
  let := E.base.subsingleton_coefficientIndex hField
  exact congrArg P.blocks (Subsingleton.elim (E.componentSource j) i)

end UnramifiedSimilitudeDatum

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (B : BlockShape n)

/-- In a reversal-invariant block shape, opposite blocks have equal size. -/
theorem size_rev_of_reverse_eq (hB : B.reverse = B) (i : Fin B.length) :
    B.size i = B.size i.rev := by
  have h := congrArg (fun Q : BlockShape n =>
    if hi : (i : ℕ) < Q.length then Q.size ⟨i.val, hi⟩ else 0) hB
  have hi : (i : ℕ) < B.reverse.length := i.isLt
  simpa only [dite_eq_left hi, dite_eq_left i.isLt, Fin.eta, BlockShape.reverse_size]
    using h.symm

/-- Antidiagonal reversal takes a coordinate in a block to the reversed
coordinate in the opposite block. -/
theorem rev_index_of_reverse_eq (hB : B.reverse = B) (i : Fin B.length)
    (a : Fin (B.size i)) :
    (B.index i a).rev = B.index i.rev (Fin.cast (size_rev_of_reverse_eq B hB i) a.rev) := by
  apply Fin.ext
  rw [Fin.val_rev, B.val_index_eq_blockOffset, B.val_index_eq_blockOffset]
  simp only [Fin.val_cast, Fin.val_rev]
  have h := B.blockOffset_reverse_add (i.rev : ℕ) i.rev.isLt.le
  rw [hB, show B.length - (i.rev : ℕ) = (i : ℕ) + 1 by rw [Fin.val_rev]; omega,
    B.blockOffset_succ i.isLt] at h
  change B.blockOffset (i.rev : ℕ) + (B.blockOffset (i : ℕ) + B.size i) = n at h
  rw [Fin.val_rev] at h
  have ha := a.isLt
  omega

private def matrixUnitCoordinates : C.H ≃* GeneralLinear n C.M :=
  Units.mapEquiv C.unitary.matrixCoordinates.symm.toMulEquiv

private def inverseAdjointMatrix : GeneralLinear n C.M ≃* GeneralLinear n C.M :=
  C.matrixUnitCoordinates.symm.trans (C.adjoint.inverseUnits.trans C.matrixUnitCoordinates)

private theorem inverseAdjointMatrix_entry (x : GeneralLinear n C.M) (i j : Fin n) :
    C.inverseAdjointMatrix x i j = C.unitary.coefficientConjugation (x⁻¹ j.rev i.rev) := by
  funext w
  change C.adjoint ((C.matrixUnitCoordinates.symm x)⁻¹ : C.H).val w i j = _
  rw [C.adjoint_entry, ← map_inv]
  rfl

/-- Inverse adjoint transports the opposite diagonal block into the current block. -/
def inverseAdjointOppositeBlock (hB : B.reverse = B) (i : Fin B.length) :
    GeneralLinear (B.size i.rev) C.M ≃* GeneralLinear (B.size i) C.M :=
  (reindex (R := C.M) (finCongr (size_rev_of_reverse_eq B hB i)).symm).trans
    (C.antidiagonalRank (B.size i)).inverseAdjointMatrix

private theorem inverseAdjointOppositeBlock_entry (hB : B.reverse = B) (i : Fin B.length)
    (x : GeneralLinear (B.size i.rev) C.M) (a b : Fin (B.size i)) :
    C.inverseAdjointOppositeBlock B hB i x a b =
      C.unitary.coefficientConjugation
        (x⁻¹ (Fin.cast (size_rev_of_reverse_eq B hB i) b.rev)
          (Fin.cast (size_rev_of_reverse_eq B hB i) a.rev)) := by
  let e := reindex (R := C.M) (finCongr (size_rev_of_reverse_eq B hB i)).symm
  change (C.antidiagonalRank (B.size i)).inverseAdjointMatrix (e x) a b = _
  rw [inverseAdjointMatrix_entry]
  change C.unitary.coefficientConjugation ((e x)⁻¹ b.rev a.rev) = _
  rw [← e.map_inv]
  rfl

private theorem inverseAdjointMatrix_leviEmbedding (hB : B.reverse = B) (x : B.Levi C.M) :
    C.inverseAdjointMatrix (B.leviEmbedding C.M x) =
      B.leviEmbedding C.M (fun i => C.inverseAdjointOppositeBlock B hB i (x i.rev)) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
  let y : B.Levi C.M := fun i => C.inverseAdjointOppositeBlock B hB i (x i.rev)
  change C.inverseAdjointMatrix (B.leviEmbedding C.M x) (B.index k a) (B.index l b) =
    B.leviEmbedding C.M y (B.index k a) (B.index l b)
  rw [C.inverseAdjointMatrix_entry, ← map_inv, rev_index_of_reverse_eq B hB,
    rev_index_of_reverse_eq B hB]
  by_cases hkl : k = l
  · subst l
    rw [B.leviEmbedding_apply_same, B.leviEmbedding_apply_same]
    exact (C.inverseAdjointOppositeBlock_entry B hB k (x k.rev) a b).symm
  · have hlk : l.rev ≠ k.rev := fun he => hkl (Fin.rev_injective he.symm)
    rw [B.leviEmbedding_apply_ne _ _ _ _ hlk, map_zero, B.leviEmbedding_apply_ne _ _ _ _ hkl]

private theorem linearMatrix_offBlock (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B)
    (x : C.standardLevi P) (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j))
    (hij : i ≠ j) : C.linearMatrix x.val (B.index i a) (B.index j b) = 0 := by
  funext w
  have h := (C.mem_standardLevi_iff P x.val).mp x.property w
  rw [hP w] at h
  change MulEquiv.piUnits (C.matrixUnit x.val) w (B.index i a) (B.index j b) = 0
  exact (mem_leviSubgroup_iff_offBlock_eq_zero B _).mp h i j a b hij

/-- For a shape common to all coefficient components, extract the diagonal
general linear blocks over the full coefficient algebra. -/
def leviBlocks (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B) :
    C.standardLevi P →* B.Levi C.M := by
  let f : C.standardLevi P →* GeneralLinear n C.M := C.linearMatrix.comp (C.standardLevi P).subtype
  have hf (x : C.standardLevi P) : f x ∈ B.parabolic C.M := by
    refine (B.mem_parabolic_iff C.M (f x)).mpr fun i j a b hji => ?_
    exact C.linearMatrix_offBlock B P hP x i j a b (ne_of_gt hji)
  exact (B.leviProjection C.M).comp (f.codRestrict _ hf)

theorem leviEmbedding_leviBlocks (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B)
    (x : C.standardLevi P) :
    B.leviEmbedding C.M (C.leviBlocks B P hP x) = C.linearMatrix x.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
  change B.leviEmbedding C.M (C.leviBlocks B P hP x) (B.index k a) (B.index l b) =
    C.linearMatrix x.val (B.index k a) (B.index l b)
  by_cases hkl : k = l
  · subst l
    rw [B.leviEmbedding_apply_same]
    rfl
  · rw [B.leviEmbedding_apply_ne C.M _ _ _ hkl, C.linearMatrix_offBlock B P hP x k l a b hkl]

private def scalarMatrixUnits (k : ℕ) : Sˣ →* GeneralLinear k C.M :=
  Units.map ((Matrix.scalar (Fin k)).comp C.scalar).toMonoidHom

private theorem scalarMatrixUnits_entry (k : ℕ) (μ : Sˣ) (i j : Fin k) :
    C.scalarMatrixUnits k μ i j = if i = j then C.scalar μ else 0 := by
  change Matrix.scalar (Fin k) (C.scalar μ) i j = _
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

private theorem scalarMatrixUnits_commute (k : ℕ) (μ : Sˣ) (g : GeneralLinear k C.M) :
    Commute (C.scalarMatrixUnits k μ) g := by
  apply Units.ext
  exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

private theorem leviEmbedding_scalarMatrixUnits (μ : Sˣ) :
    B.leviEmbedding C.M (fun i => C.scalarMatrixUnits (B.size i) μ) =
      C.scalarMatrixUnits n μ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
  change B.leviEmbedding C.M (fun i => C.scalarMatrixUnits (B.size i) μ)
    (B.index k a) (B.index l b) = C.scalarMatrixUnits n μ (B.index k a) (B.index l b)
  rw [C.scalarMatrixUnits_entry]
  by_cases hkl : k = l
  · subst l
    rw [B.leviEmbedding_apply_same, scalarMatrixUnits_entry]
    simp only [(B.index k).injective.eq_iff]
  · have hne : B.index k a ≠ B.index l b := fun he =>
      hkl (congrArg Sigma.fst (B.indexEquiv.injective he))
    rw [B.leviEmbedding_apply_ne C.M _ _ _ hkl, ite_eq_right hne]

private theorem mem_similitudes_iff_inverseAdjointMatrix (g : C.H) (μ : Sˣ) :
    (g, μ) ∈ C.adjoint.similitudes ↔
      C.matrixUnitCoordinates g = C.scalarMatrixUnits n μ *
        C.inverseAdjointMatrix (C.matrixUnitCoordinates g) := by
  change g = AlgebraInvolution.scalarUnits μ * C.adjoint.inverseUnits g ↔ _
  rw [show C.inverseAdjointMatrix (C.matrixUnitCoordinates g) =
      C.matrixUnitCoordinates (C.adjoint.inverseUnits g) from by
    unfold inverseAdjointMatrix
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]]
  change _ ↔ C.matrixUnitCoordinates g =
    C.matrixUnitCoordinates (AlgebraInvolution.scalarUnits μ) *
      C.matrixUnitCoordinates (C.adjoint.inverseUnits g)
  rw [← map_mul, C.matrixUnitCoordinates.injective.eq_iff]

private def blockCompanion (hB : B.reverse = B) : B.Levi C.M × Sˣ →* B.Levi C.M where
  toFun x i := C.scalarMatrixUnits (B.size i) x.2 *
    C.inverseAdjointOppositeBlock B hB i (x.1 i.rev)
  map_one' := by
    funext i
    simp only [Prod.snd_one, Prod.fst_one, Pi.one_apply, map_one, mul_one]
  map_mul' x y := by
    funext i
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul]
    exact (C.scalarMatrixUnits_commute (B.size i) y.2
      (C.inverseAdjointOppositeBlock B hB i (x.1 i.rev))).mul_mul_mul_comm _ _

/-- Diagonal block tuples with their common similitude multiplier. -/
def blockSimilitudes (hB : B.reverse = B) : Subgroup (B.Levi C.M × Sˣ) :=
  (MonoidHom.fst (B.Levi C.M) Sˣ).eqLocus (C.blockCompanion B hB)

theorem mem_blockSimilitudes_iff (hB : B.reverse = B) (x : B.Levi C.M × Sˣ) :
    x ∈ C.blockSimilitudes B hB ↔ ∀ i, x.1 i =
      C.scalarMatrixUnits (B.size i) x.2 *
        C.inverseAdjointOppositeBlock B hB i (x.1 i.rev) := by
  change x.1 = C.blockCompanion B hB x ↔ _
  exact funext_iff

private theorem blockSimilitudes_iff_ambient (hB : B.reverse = B) (x : B.Levi C.M × Sˣ) :
    x ∈ C.blockSimilitudes B hB ↔
      (C.matrixUnitCoordinates.symm (B.leviEmbedding C.M x.1), x.2) ∈ C.adjoint.similitudes := by
  rw [C.mem_similitudes_iff_inverseAdjointMatrix, MulEquiv.apply_symm_apply,
    C.inverseAdjointMatrix_leviEmbedding B hB, ← C.leviEmbedding_scalarMatrixUnits B, ← map_mul,
    (B.leviEmbedding_injective C.M).eq_iff]
  rfl

private theorem leviEmbedding_mem_standardLevi (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (x : B.Levi C.M) (g : C.G)
    (hg : C.linearMatrix g = B.leviEmbedding C.M x) : g ∈ C.standardLevi P := by
  apply (C.mem_standardLevi_iff P g).mpr
  intro w
  rw [hP w]
  refine (mem_leviSubgroup_iff_offBlock_eq_zero B _).mpr fun i j a b hij => ?_
  change C.linearMatrix g (B.index i a) (B.index j b) w = 0
  rw [hg, B.leviEmbedding_apply_ne C.M x a b hij]
  rfl

/-- A standard Levi in uniform block coordinates is the subgroup of block
tuples satisfying the opposite-block similitude equations. -/
def leviBlockEquiv (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) :
    C.standardLevi P ≃* C.blockSimilitudes B hB where
  toFun x := ⟨(C.leviBlocks B P hP x, C.multiplier x.val), by
    apply (C.blockSimilitudes_iff_ambient B hB _).mpr
    change (C.matrixUnitCoordinates.symm (B.leviEmbedding C.M (C.leviBlocks B P hP x)),
      C.multiplier x.val) ∈ C.adjoint.similitudes
    rw [C.leviEmbedding_leviBlocks B P hP,
      show C.linearMatrix x.val = C.matrixUnitCoordinates (C.matrixUnit x.val) from rfl,
      MulEquiv.symm_apply_apply]
    exact x.val.property⟩
  invFun x := by
    let g : C.G := ⟨(C.matrixUnitCoordinates.symm (B.leviEmbedding C.M x.val.1), x.val.2),
      (C.blockSimilitudes_iff_ambient B hB x.val).mp x.property⟩
    exact ⟨g, C.leviEmbedding_mem_standardLevi B P hP _ g
      (C.matrixUnitCoordinates.apply_symm_apply _)⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change C.matrixUnitCoordinates.symm (B.leviEmbedding C.M (C.leviBlocks B P hP x)) =
        C.matrixUnit x.val
      rw [C.leviEmbedding_leviBlocks B P hP]
      exact C.matrixUnitCoordinates.symm_apply_apply _
    · rfl
  right_inv := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · apply (B.leviEmbedding_injective C.M)
      rw [C.leviEmbedding_leviBlocks B P hP]
      exact C.matrixUnitCoordinates.apply_symm_apply _
    · rfl
  map_mul' x y := Subtype.ext
    (Prod.ext ((C.leviBlocks B P hP).map_mul x y) (C.multiplier.map_mul x.val y.val))

private theorem inverseAdjointMatrix_involutive :
    Function.Involutive C.inverseAdjointMatrix := by
  intro x
  change C.matrixUnitCoordinates (C.adjoint.inverseUnits (C.matrixUnitCoordinates.symm
    (C.matrixUnitCoordinates (C.adjoint.inverseUnits (C.matrixUnitCoordinates.symm x))))) = x
  rw [MulEquiv.symm_apply_apply]
  change C.matrixUnitCoordinates
    (C.adjoint.units (C.adjoint.units (C.matrixUnitCoordinates.symm x)⁻¹)⁻¹) = x
  rw [AlgebraInvolution.units_inv, AlgebraInvolution.units_units, inv_inv,
    MulEquiv.apply_symm_apply]

private theorem inverseAdjointMatrix_scalarMatrixUnits (μ : Sˣ) :
    C.inverseAdjointMatrix (C.scalarMatrixUnits n μ) = C.scalarMatrixUnits n μ⁻¹ := by
  change C.matrixUnitCoordinates (C.adjoint.inverseUnits (C.matrixUnitCoordinates.symm
    (C.matrixUnitCoordinates (AlgebraInvolution.scalarUnits μ)))) =
    C.matrixUnitCoordinates (AlgebraInvolution.scalarUnits μ⁻¹)
  rw [MulEquiv.symm_apply_apply, C.matrixUnitCoordinates.injective.eq_iff]
  change C.adjoint.units (AlgebraInvolution.scalarUnits μ)⁻¹ = AlgebraInvolution.scalarUnits μ⁻¹
  rw [← map_inv]
  exact Units.ext (C.adjoint.apply_algebraMap (μ⁻¹ : Sˣ).val)

private theorem leviEmbedding_blockCompanion (hB : B.reverse = B)
    (x : B.Levi C.M) (μ : Sˣ) :
    B.leviEmbedding C.M (C.blockCompanion B hB (x, μ)) =
      C.scalarMatrixUnits n μ * C.inverseAdjointMatrix (B.leviEmbedding C.M x) := by
  change B.leviEmbedding C.M ((fun i => C.scalarMatrixUnits (B.size i) μ) *
    (fun i => C.inverseAdjointOppositeBlock B hB i (x i.rev))) = _
  rw [map_mul, C.leviEmbedding_scalarMatrixUnits, ← C.inverseAdjointMatrix_leviEmbedding]

private theorem blockCompanion_involutive (hB : B.reverse = B) (μ : Sˣ) :
    Function.Involutive (fun x : B.Levi C.M => C.blockCompanion B hB (x, μ)) := by
  intro x
  apply (B.leviEmbedding_injective C.M)
  rw [C.leviEmbedding_blockCompanion B hB, C.leviEmbedding_blockCompanion B hB, map_mul,
    C.inverseAdjointMatrix_scalarMatrixUnits, C.inverseAdjointMatrix_involutive,
    ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- The first block in each distinct pair of opposite blocks. -/
abbrev LeadingBlock := {i : Fin B.length // i < i.rev}

/-- The block indices fixed by reversal. -/
abbrev MiddleBlock := {i : Fin B.length // i = i.rev}

instance : Subsingleton (MiddleBlock B) := ⟨by
  intro i j
  apply Subtype.ext
  apply Fin.ext
  have hi := congrArg Fin.val i.property
  have hj := congrArg Fin.val j.property
  rw [Fin.val_rev] at hi hj
  omega⟩

private theorem inverseAdjointOppositeBlock_of_fixed (hB : B.reverse = B) (x : B.Levi C.M)
    (i : MiddleBlock B) :
    C.inverseAdjointOppositeBlock B hB i.val (x i.val.rev) =
      (C.antidiagonalRank (B.size i.val)).inverseAdjointMatrix (x i.val) := by
  have hreindex (j : Fin B.length) (hij : i.val = j) :
      reindex (R := C.M) (finCongr (congrArg B.size hij)).symm (x j) = x i.val := by
    subst j
    rfl
  apply congrArg (C.antidiagonalRank (B.size i.val)).inverseAdjointMatrix
  exact hreindex i.val.rev i.property

private def middleBlockProjection (i : MiddleBlock B) :
    (∀ i : MiddleBlock B, GeneralLinear (B.size i.val) C.M) × Sˣ →*
      (C.antidiagonalRank (B.size i.val)).H × Sˣ where
  toFun x := ((C.antidiagonalRank (B.size i.val)).matrixUnitCoordinates.symm (x.1 i), x.2)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' x y := Prod.ext (map_mul _ (x.1 i) (y.1 i)) rfl

/-- The middle block with its multiplier, or just the multiplier if reversal
has no fixed block. -/
def middleBlockSimilitudes :
    Subgroup ((∀ i : MiddleBlock B, GeneralLinear (B.size i.val) C.M) × Sˣ) :=
  ⨅ i : MiddleBlock B, ((C.antidiagonalRank (B.size i.val)).adjoint.similitudes).comap
    (C.middleBlockProjection B i)

private theorem mem_middleBlockSimilitudes_iff (x : B.Levi C.M × Sˣ) (hB : B.reverse = B) :
    ((fun i : MiddleBlock B => x.1 i.val), x.2) ∈ C.middleBlockSimilitudes B ↔
      ∀ i : MiddleBlock B, x.1 i.val = C.blockCompanion B hB x i.val := by
  rw [middleBlockSimilitudes, Subgroup.mem_iInf]
  apply forall_congr'
  intro i
  change ((C.antidiagonalRank (B.size i.val)).matrixUnitCoordinates.symm (x.1 i.val), x.2) ∈
      (C.antidiagonalRank (B.size i.val)).adjoint.similitudes ↔ _
  rw [mem_similitudes_iff_inverseAdjointMatrix, MulEquiv.apply_symm_apply,
    ← C.inverseAdjointOppositeBlock_of_fixed B hB x.1 i]
  rfl

private theorem rev_lt_of_not_lt_of_not_eq {i : Fin B.length}
    (hl : ¬ i < i.rev) (hm : ¬ i = i.rev) : i.rev < i :=
  lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm hm)

private def assembleLeviBlocks (hB : B.reverse = B)
    (y : ∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M)
    (z : C.middleBlockSimilitudes B) : B.Levi C.M :=
  fun i =>
    if hl : i < i.rev then y ⟨i, hl⟩
    else if hm : i = i.rev then z.val.1 ⟨i, hm⟩
    else
      C.scalarMatrixUnits (B.size i) z.val.2 *
        C.inverseAdjointOppositeBlock B hB i
          (y ⟨i.rev, by
            rw [Fin.rev_rev]
            exact rev_lt_of_not_lt_of_not_eq B hl hm⟩)

private theorem assembleLeviBlocks_leading (hB : B.reverse = B)
    (y : ∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M)
    (z : C.middleBlockSimilitudes B) (i : LeadingBlock B) :
    C.assembleLeviBlocks B hB y z i.val = y i := by
  simp only [assembleLeviBlocks, dite_eq_left i.property]

private theorem assembleLeviBlocks_middle (hB : B.reverse = B)
    (y : ∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M)
    (z : C.middleBlockSimilitudes B) (i : MiddleBlock B) :
    C.assembleLeviBlocks B hB y z i.val = z.val.1 i := by
  have hl : ¬ i.val < i.val.rev := by rw [← i.property]; exact lt_irrefl _
  simp only [assembleLeviBlocks, dite_eq_right hl, dite_eq_left i.property]

private theorem assembleLeviBlocks_trailing (hB : B.reverse = B)
    (y : ∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M)
    (z : C.middleBlockSimilitudes B) (i : Fin B.length) (hi : i.rev < i) :
    C.assembleLeviBlocks B hB y z i =
      C.blockCompanion B hB (C.assembleLeviBlocks B hB y z, z.val.2) i := by
  have hl : i.rev < i.rev.rev := by simpa only [Fin.rev_rev] using hi
  change C.assembleLeviBlocks B hB y z i =
    C.scalarMatrixUnits (B.size i) z.val.2 *
      C.inverseAdjointOppositeBlock B hB i (C.assembleLeviBlocks B hB y z i.rev)
  rw [C.assembleLeviBlocks_leading B hB y z ⟨i.rev, hl⟩]
  simp only [assembleLeviBlocks, dite_eq_right (not_lt_of_gt hi), dite_eq_right (ne_of_gt hi)]

private theorem assembleLeviBlocks_mem (hB : B.reverse = B)
    (y : ∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M)
    (z : C.middleBlockSimilitudes B) :
    (C.assembleLeviBlocks B hB y z, z.val.2) ∈ C.blockSimilitudes B hB := by
  let x := C.assembleLeviBlocks B hB y z
  have hm : ((fun i : MiddleBlock B => x i.val), z.val.2) ∈ C.middleBlockSimilitudes B := by
    have he : (fun i : MiddleBlock B => x i.val) = z.val.1 :=
      funext (C.assembleLeviBlocks_middle B hB y z)
    rw [he]
    exact z.property
  change x = C.blockCompanion B hB (x, z.val.2)
  funext i
  rcases lt_trichotomy i i.rev with hi | hi | hi
  · have hrev : i.rev.rev < i.rev := by simpa only [Fin.rev_rev] using hi
    have hx := C.assembleLeviBlocks_trailing B hB y z i.rev hrev
    calc
      x i = C.blockCompanion B hB (C.blockCompanion B hB (x, z.val.2), z.val.2) i :=
        (congrFun (C.blockCompanion_involutive B hB z.val.2 x) i).symm
      _ = C.blockCompanion B hB (x, z.val.2) i :=
        congrArg (fun t => C.scalarMatrixUnits (B.size i) z.val.2 *
          C.inverseAdjointOppositeBlock B hB i t) hx.symm
  · exact (C.mem_middleBlockSimilitudes_iff B (x, z.val.2) hB).mp hm ⟨i, hi⟩
  · exact C.assembleLeviBlocks_trailing B hB y z i hi

/-- Restriction to one block of each opposite pair and the middle factor
is a group isomorphism. -/
def blockSimilitudesProductEquiv (hB : B.reverse = B) :
    C.blockSimilitudes B hB ≃*
      (∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M) × C.middleBlockSimilitudes B where
  toFun x := (fun i => x.val.1 i.val, ⟨(fun i => x.val.1 i.val, x.val.2), by
    apply (C.mem_middleBlockSimilitudes_iff B x.val hB).mpr
    exact fun i => (C.mem_blockSimilitudes_iff B hB x.val).mp x.property i.val⟩)
  invFun x := ⟨(C.assembleLeviBlocks B hB x.1 x.2, x.2.val.2),
    C.assembleLeviBlocks_mem B hB x.1 x.2⟩
  left_inv x := by
    let y : ∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M := fun i => x.val.1 i.val
    let z : C.middleBlockSimilitudes B := ⟨(fun i => x.val.1 i.val, x.val.2), by
      apply (C.mem_middleBlockSimilitudes_iff B x.val hB).mpr
      exact fun i => (C.mem_blockSimilitudes_iff B hB x.val).mp x.property i.val⟩
    apply Subtype.ext
    change (C.assembleLeviBlocks B hB y z, z.val.2) = x.val
    refine Prod.ext ?_ rfl
    funext i
    rcases lt_trichotomy i i.rev with hi | hi | hi
    · exact C.assembleLeviBlocks_leading B hB y z ⟨i, hi⟩
    · exact C.assembleLeviBlocks_middle B hB y z ⟨i, hi⟩
    · have hrev : i.rev < i.rev.rev := by simpa only [Fin.rev_rev] using hi
      change C.assembleLeviBlocks B hB y z i = x.val.1 i
      rw [C.assembleLeviBlocks_trailing B hB y z i hi]
      change C.scalarMatrixUnits (B.size i) x.val.2 *
        C.inverseAdjointOppositeBlock B hB i (C.assembleLeviBlocks B hB y z i.rev) = x.val.1 i
      rw [C.assembleLeviBlocks_leading B hB y z ⟨i.rev, hrev⟩]
      exact ((C.mem_blockSimilitudes_iff B hB x.val).mp x.property i).symm
  right_inv x := Prod.ext (funext (C.assembleLeviBlocks_leading B hB x.1 x.2))
    (Subtype.ext (Prod.ext (funext (C.assembleLeviBlocks_middle B hB x.1 x.2)) rfl))
  map_mul' _ _ := rfl

private def middleBlockProjectionEquiv (i : MiddleBlock B) :
    (∀ i : MiddleBlock B, GeneralLinear (B.size i.val) C.M) × Sˣ ≃*
      (C.antidiagonalRank (B.size i.val)).H × Sˣ := by
  letI : Unique (MiddleBlock B) := ⟨⟨i⟩, fun j => Subsingleton.elim j i⟩
  exact ((MulEquiv.piUnique (fun j : MiddleBlock B => GeneralLinear (B.size j.val) C.M)).trans
    (C.antidiagonalRank (B.size i.val)).matrixUnitCoordinates.symm).prodCongr (MulEquiv.refl Sˣ)

private theorem mem_middleBlockSimilitudes_iff_projection
    (x : (∀ i : MiddleBlock B, GeneralLinear (B.size i.val) C.M) × Sˣ) (i : MiddleBlock B) :
    x ∈ C.middleBlockSimilitudes B ↔
      C.middleBlockProjection B i x ∈ (C.antidiagonalRank (B.size i.val)).adjoint.similitudes := by
  simp only [middleBlockSimilitudes, Subgroup.mem_iInf, Subgroup.mem_comap]
  exact ⟨fun h => h i, fun h j => (show i = j from Subsingleton.elim _ _) ▸ h⟩

/-- In the presence of a middle block, the middle factor is the
antidiagonal similitude group in the rank of that block. -/
def middleBlockEquiv (i : MiddleBlock B) :
    C.middleBlockSimilitudes B ≃* (C.antidiagonalRank (B.size i.val)).G where
  toFun x := ⟨C.middleBlockProjectionEquiv B i x.val,
    (C.mem_middleBlockSimilitudes_iff_projection B x.val i).mp x.property⟩
  invFun x := ⟨(C.middleBlockProjectionEquiv B i).symm x.val, by
    apply (C.mem_middleBlockSimilitudes_iff_projection B _ i).mpr
    change (C.middleBlockProjectionEquiv B i) ((C.middleBlockProjectionEquiv B i).symm x.val) ∈ _
    rw [MulEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((C.middleBlockProjectionEquiv B i).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((C.middleBlockProjectionEquiv B i).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext ((C.middleBlockProjectionEquiv B i).map_mul x.val y.val)

/-- Without a middle block, the middle factor consists of the multipliers. -/
def middleBlockEquivMultiplier (h : IsEmpty (MiddleBlock B)) :
    C.middleBlockSimilitudes B ≃* Sˣ where
  toFun x := x.val.2
  invFun μ := ⟨(fun i => (h.false i).elim, μ), by
    rw [middleBlockSimilitudes, Subgroup.mem_iInf]
    exact fun i => (h.false i).elim⟩
  left_inv x := Subtype.ext (Prod.ext (funext fun i => (h.false i).elim) rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Every block of a proper standard Levi of uniform shape has smaller rank. -/
theorem size_lt_of_standardLevi_ne_top (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hproper : C.standardLevi P ≠ ⊤) (i : Fin B.length) :
    B.size i < n := by
  classical
  have hex : ∃ j : Fin B.length, j ≠ i := by
    by_contra! h
    apply hproper
    apply top_unique
    intro g _
    apply (C.mem_standardLevi_iff P g).mpr
    intro w
    rw [hP w]
    exact (mem_leviSubgroup_iff_offBlock_eq_zero B _).mpr fun j k a b hjk =>
      (hjk ((h j).trans (h k).symm)).elim
  obtain ⟨j, hji⟩ := hex
  have hj : B.size j ≤ ∑ t ∈ Finset.univ.erase i, B.size t :=
    Finset.single_le_sum (fun t _ => Nat.zero_le (B.size t))
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
  have hsum := Finset.add_sum_erase Finset.univ B.size (Finset.mem_univ i)
  rw [B.sum_eq] at hsum
  have hpos := B.positive j
  omega

private theorem continuous_matrixUnitCoordinates : Continuous C.matrixUnitCoordinates :=
  C.unitary.matrixCoordinatesHomeomorph.symm.continuous.units_map _

private theorem continuous_matrixUnitCoordinates_symm : Continuous C.matrixUnitCoordinates.symm :=
  C.unitary.matrixCoordinatesHomeomorph.continuous.units_map _

private theorem continuous_inverseAdjointMatrix : Continuous C.inverseAdjointMatrix :=
  C.continuous_matrixUnitCoordinates.comp
    (C.unitary.continuous_twist.comp C.continuous_matrixUnitCoordinates_symm)

private theorem continuous_inverseAdjointOppositeBlock (hB : B.reverse = B)
    (i : Fin B.length) : Continuous (C.inverseAdjointOppositeBlock B hB i) :=
  (C.antidiagonalRank (B.size i)).continuous_inverseAdjointMatrix.comp
    (continuous_reindex_finCongr_symm (R := C.M) (size_rev_of_reverse_eq B hB i))

private theorem continuous_scalarMatrixUnits (k : ℕ) : Continuous (C.scalarMatrixUnits k) := by
  apply Continuous.units_map
  refine continuous_matrix fun i j => ?_
  change Continuous (fun s : S => Matrix.scalar (Fin k) (C.scalar s) i j)
  by_cases hij : i = j
  · subst j
    simpa [Matrix.scalar_apply] using C.scalar_closedEmbedding.continuous
  · simpa [Matrix.scalar_apply, hij] using (continuous_const : Continuous (fun _ : S => (0 : C.M)))

private theorem continuous_leviBlocks (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) : Continuous (C.leviBlocks B P hP) :=
  (B.leviProjectionContinuous C.M).continuous.comp
    ((C.continuous_linearMatrix.comp continuous_subtype_val).subtype_mk _)

private def leviBlockEquivContinuous (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) :
    C.standardLevi P ≃ₜ* C.blockSimilitudes B hB where
  toMulEquiv := C.leviBlockEquiv B P hP hB
  continuous_toFun := ((C.continuous_leviBlocks B P hP).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    ((((C.continuous_matrixUnitCoordinates_symm.comp (B.leviEmbeddingContinuous C.M).continuous).comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

private theorem continuous_assembleLeviBlocks (hB : B.reverse = B) :
    Continuous (fun x : (∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M) ×
      C.middleBlockSimilitudes B => C.assembleLeviBlocks B hB x.1 x.2) := by
  apply continuous_pi
  intro i
  simp only [assembleLeviBlocks]
  split
  · exact (continuous_apply _).comp continuous_fst
  · split
    · exact (continuous_apply _).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    · exact ((C.continuous_scalarMatrixUnits (B.size i)).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).mul
          ((C.continuous_inverseAdjointOppositeBlock B hB i).comp
            ((continuous_apply _).comp continuous_fst))

private def blockSimilitudesProductEquivContinuous (hB : B.reverse = B) :
    C.blockSimilitudes B hB ≃ₜ*
      (∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M) × C.middleBlockSimilitudes B where
  toMulEquiv := C.blockSimilitudesProductEquiv B hB
  continuous_toFun :=
    let h₁ := continuous_fst.comp (continuous_subtype_val :
      Continuous (Subtype.val : C.blockSimilitudes B hB → B.Levi C.M × Sˣ))
    let h₂ := continuous_snd.comp (continuous_subtype_val :
      Continuous (Subtype.val : C.blockSimilitudes B hB → B.Levi C.M × Sˣ))
    (continuous_pi fun i : LeadingBlock B => (continuous_apply i.val).comp h₁).prodMk
      (((continuous_pi fun i : MiddleBlock B => (continuous_apply i.val).comp h₁).prodMk h₂).subtype_mk _)
  continuous_invFun := ((C.continuous_assembleLeviBlocks B hB).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- In the uniform shape, restriction to the leading and middle blocks is
a topological group isomorphism. -/
def leviProductEquiv (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) :
    C.standardLevi P ≃ₜ*
      (∀ i : LeadingBlock B, GeneralLinear (B.size i.val) C.M) × C.middleBlockSimilitudes B :=
  (C.leviBlockEquivContinuous B P hP hB).trans (C.blockSimilitudesProductEquivContinuous B hB)

@[simp] theorem leviProductEquiv_leading (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (x : C.standardLevi P)
    (i : LeadingBlock B) :
    (C.leviProductEquiv B P hP hB x).1 i = C.leviBlocks B P hP x i.val := rfl

@[simp] theorem leviProductEquiv_middle (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (x : C.standardLevi P)
    (i : MiddleBlock B) :
    (C.leviProductEquiv B P hP hB x).2.val.1 i = C.leviBlocks B P hP x i.val := rfl

@[simp] theorem leviProductEquiv_multiplier (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (x : C.standardLevi P) :
    (C.leviProductEquiv B P hP hB x).2.val.2 = C.multiplier x.val := rfl

/-- The middle block isomorphism preserves the subgroup and matrix topologies. -/
def middleBlockEquivContinuous (i : MiddleBlock B) :
    C.middleBlockSimilitudes B ≃ₜ* (C.antidiagonalRank (B.size i.val)).G where
  toMulEquiv := C.middleBlockEquiv B i
  continuous_toFun :=
    (((C.antidiagonalRank (B.size i.val)).continuous_matrixUnitCoordinates_symm.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    refine (Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    refine continuous_pi fun j => ?_
    have he : j = i := Subsingleton.elim j i
    subst j
    exact (C.antidiagonalRank (B.size i.val)).continuous_matrixUnitCoordinates.comp
      (continuous_fst.comp continuous_subtype_val)

/-- In the absence of a middle block, the factor topology is the topology on
the units of the multiplier ring. -/
def middleBlockEquivMultiplierContinuous (h : IsEmpty (MiddleBlock B)) :
    C.middleBlockSimilitudes B ≃ₜ* Sˣ where
  toMulEquiv := C.middleBlockEquivMultiplier B h
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun :=
    ((continuous_pi fun i => (h.false i).elim).prodMk continuous_id).subtype_mk _

@[simp] theorem linearMatrix_middleBlockEquivContinuous (i : MiddleBlock B)
    (x : C.middleBlockSimilitudes B) :
    (C.antidiagonalRank (B.size i.val)).linearMatrix (C.middleBlockEquivContinuous B i x) =
      x.val.1 i := by
  exact (C.antidiagonalRank (B.size i.val)).matrixUnitCoordinates.apply_symm_apply _

@[simp] theorem multiplier_middleBlockEquivContinuous (i : MiddleBlock B)
    (x : C.middleBlockSimilitudes B) :
    (C.antidiagonalRank (B.size i.val)).multiplier (C.middleBlockEquivContinuous B i x) =
      x.val.2 := rfl

end SimilitudeModel

end Langlands.BaseChange.Unitary
