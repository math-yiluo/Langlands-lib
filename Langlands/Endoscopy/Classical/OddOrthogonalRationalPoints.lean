import Langlands.Endoscopy.Classical.OddOrthogonalRationalChart
import Langlands.Endoscopy.Classical.SplitBCBlockFormProof
import Langlands.Endoscopy.Classical.SplitBCOddLattice
import Langlands.Endoscopy.CoTempered.RationalRealization
import Langlands.GroupScheme.Rational.UnipotentCompactProP
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.Reductive.GeneralLinear

/-! # The odd special orthogonal group in antidiagonal coordinates -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix Classical

namespace Langlands.Endoscopy.SplitBC.OddOrthogonal
open GroupScheme OddOrthogonalMatrix
open Langlands.AlgebraicGeometry.PointTopology
universe u

variable (F : Type u) [Field F] (n : ℕ)
local notation "ι" => OddOrthogonalMatrix.Index (Fin n)
local notation "N" => size Family.oddSO n
local notation "J" => gram Family.oddSO n F
local notation "P" => OddOrthogonalMatrix.polarMatrix (Fin n) F

private theorem blockIndex_ne_mid (a : Fin n ⊕ Fin n) : blockIndex Family.oddSO n a ≠ oddMid n := by
  intro he
  have h := congrArg Fin.val he
  cases a <;> simp only [blockIndex, val_oddMid, row, Fin.val_rev, size] at h <;> omega

/-- Position the axis in the centre and reverse the right hyperbolic vectors. -/
def order : ι ≃ Fin N :=
  Equiv.ofBijective (Sum.elim (fun _ => oddMid n) (blockIndex Family.oddSO n)) (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by
      simp [OddOrthogonalMatrix.Index, size, two_mul, Nat.add_comm]⟩
    rintro (⟨⟩ | a) (⟨⟩ | b) h
    · rfl
    · exact ((blockIndex_ne_mid n b) h.symm).elim
    · exact ((blockIndex_ne_mid n a) h).elim
    · exact congrArg Sum.inr (blockIndex_injective Family.oddSO n h))

theorem gram_mul_self : J * J = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [gram, Matrix.one_apply, eq_comm]
  · intro k _ hk
    simp [gram, hk]
  · simp

private theorem transpose_preserves_iff (g : Mat Family.oddSO n F) :
    gᵀ * J * g = J ↔ g * J * gᵀ = J := by
  have h (A B : Mat Family.oddSO n F) : A * J * B = J ↔ (A * J) * (B * J) = 1 := by
    rw [← Matrix.mul_assoc]
    refine ⟨fun he => by rw [he, gram_mul_self], fun he => ?_⟩
    have hh := congrArg (· * J) he
    rwa [Matrix.mul_assoc _ J J, gram_mul_self, Matrix.mul_one, Matrix.one_mul] at hh
  rw [h, h g, mul_eq_one_comm]

variable [CharZero F]
local notation "S" => (latticeScale (n := n) Family.oddSO F)

theorem scale_val : (S).val = Matrix.diagonal (fun i : Fin N => if n < i.val then (2 : F) else 1) := by
  ext i j
  rw [latticeScale, SelfDualBlocks.monomial_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [pinScale, apply_ite Units.val]
  · simp [h]

omit [CharZero F] in
private theorem scaled_polar_entry (a b : ι) :
    (if n < (order n a).val then (2 : F) else 1) * P a b *
      (if n < (order n b).val then (2 : F) else 1) = 2 * J (order n a) (order n b) := by
  have hlt (i : Fin n) : ¬ n < (row Family.oddSO i).val := Nat.not_lt.mpr i.isLt.le
  have hgt (i : Fin n) : n < (row Family.oddSO i).rev.val := by
    simp only [row, Fin.val_rev, size]; omega
  rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b
  · change (if n < n then (2 : F) else 1) * _ * (if n < n then (2 : F) else 1) =
      2 * J (oddMid n) (oddMid n)
    simp [gram, rev_oddMid, OddOrthogonalMatrix.polarMatrix, Matrix.ofNat_apply]
  · have h := blockIndex_ne_mid n b
    simp [order, OddOrthogonalMatrix.polarMatrix, gram, rev_oddMid, h]
  · have h : oddMid n ≠ (blockIndex Family.oddSO n a).rev := by
      intro he
      exact blockIndex_ne_mid n a (by rw [← Fin.rev_rev (blockIndex Family.oddSO n a), ← he, rev_oddMid])
    simp [order, OddOrthogonalMatrix.polarMatrix, gram, h]
  · change _ * OrthogonalMatrix.polarMatrix (Fin n) F a b * _ =
      2 * ((J).submatrix (blockIndex Family.oddSO n) (blockIndex Family.oddSO n)) a b
    rw [gram_oddSO_block]
    cases a <;> cases b <;>
      simp [order, blockIndex, hlt, hgt, -Fin.val_rev, OrthogonalMatrix.polarMatrix, mul_comm]

/-- The scale of the odd lattice converts the reindexed polar form into twice
    the antidiagonal form. -/
theorem scaled_polar : (S).val * Matrix.reindex (order n) (order n) P * (S).valᵀ = (2 : F) • J := by
  rw [scale_val, Matrix.diagonal_transpose]
  ext i j
  obtain ⟨a, rfl⟩ := (order n).surjective i
  obtain ⟨b, rfl⟩ := (order n).surjective j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact scaled_polar_entry F n a b

omit [CharZero F] in
/-- A change of coordinates for row-form isometries. -/
private theorem conj_preserves_iff {m : Type} [Fintype m] [DecidableEq m]
    (c g : GL m F) (Q : Matrix m m F) :
    let x := (c * g * c⁻¹).val
    x * (c.val * Q * c.valᵀ) * xᵀ = c.val * Q * c.valᵀ ↔ g.val * Q * g.valᵀ = Q := by
  let x := (c * g * c⁻¹).val
  have h : x * c.val = c.val * g.val := by
    dsimp only [x]
    rw [← Units.val_mul, inv_mul_cancel_right, Units.val_mul]
  have ht : c.valᵀ * xᵀ = g.valᵀ * c.valᵀ := by rw [← Matrix.transpose_mul, h, Matrix.transpose_mul]
  change x * _ * xᵀ = _ ↔ _
  rw [Matrix.mul_assoc x _ xᵀ, Matrix.mul_assoc _ c.valᵀ xᵀ, ht,
    ← Matrix.mul_assoc x, ← Matrix.mul_assoc x, h]
  simp only [Matrix.mul_assoc]
  rw [c.isUnit.mul_right_inj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ((Matrix.isUnit_transpose _).mpr c.isUnit).mul_left_inj, Matrix.mul_assoc]

/-- Reindexing followed by diagonal conjugation, as a group isomorphism. -/
def coordinates : GL ι F ≃* GL (Fin N) F :=
  (GroupScheme.GeneralLinear.matrixReindex (order n) F).trans (MulAut.conj S)

theorem coordinates_mem (g : GL ι F) :
    coordinates F n g ∈ points Family.oddSO n F ↔ g.val * P * g.valᵀ = P ∧ g.val.det = 1 := by
  rw [points, Subgroup.mem_inf, ite_eq_left rfl, MonoidHom.mem_ker, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  let r := Matrix.reindexRingEquiv F (order n)
  let y := GroupScheme.GeneralLinear.matrixReindex (order n) F g
  change (S * y * S⁻¹).valᵀ * J * (S * y * S⁻¹).val = J ∧ (S * y * S⁻¹).val.det = 1 ↔ _
  rw [transpose_preserves_iff]
  apply and_congr
  · have he := conj_preserves_iff F S y (r P)
    have hr : (S).val * r P * (S).valᵀ = (2 : F) • J := scaled_polar F n
    dsimp only at he
    rw [hr, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj (two_ne_zero : (2 : F) ≠ 0)] at he
    refine he.trans ?_
    change r g.val * r P * r g.valᵀ = r P ↔ _
    rw [← map_mul, ← map_mul, r.injective.eq_iff]
  · rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]
    exact iff_of_eq (congrArg (· = 1) (Matrix.det_reindex_self (order n) g.val))

local notation "R" => CommRingCat.of F
local notation "test" => Over.mk (𝟙 (Spec R))
local notation "𝔾" => OddOrthogonalMatrix.groupScheme (Fin n) F
local notation "A" => GroupScheme.GeneralLinear.groupScheme (Fin N) R
local notation "gl" => GroupScheme.GeneralLinear.rationalPointsEquiv N R
local notation "e₀" => GroupScheme.GeneralLinear.globalSectionsEquiv R
local notation "Q₀" => OddOrthogonalMatrix.formMatrix (Fin n) F

private theorem alt_iff (g : GL ι F) :
    OrthogonalMatrix.IsAlt (g.val * Q₀ * g.valᵀ - Q₀) ↔ g.val * P * g.valᵀ = P := by
  have hp : Q₀ + (Q₀)ᵀ = P := by
    rw [← polar_form, OddOrthogonalMatrix.form, Quaternionic.FirstKindInvolution.scalar_polar_mk]
  let D := g.val * Q₀ * g.valᵀ - Q₀
  have hD : D + Dᵀ = g.val * P * g.valᵀ - P := by
    rw [← hp]
    simp only [D, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  change OrthogonalMatrix.IsAlt D ↔ _
  conv_rhs => rw [← sub_eq_zero, ← hD]
  rw [OrthogonalMatrix.isAlt_iff]
  refine ⟨And.left, fun h => ⟨h, fun i => ?_⟩⟩
  apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
  rw [mul_zero, two_mul]
  exact congrArg (fun M : Matrix ι ι F => M i i) h

private theorem field_mem (g : GL ι Γ((test).left, ⊤)) :
    g ∈ (pointMatrix F test).range ↔
      coordinates F n (GroupScheme.GeneralLinear.glRingEquiv e₀ g) ∈ points .oddSO n F := by
  rw [mem_range_pointMatrix_iff, coordinates_mem, ← alt_iff]
  let E : Matrix ι ι Γ((test).left, ⊤) ≃+* Matrix ι ι F := (e₀).mapMatrix
  let D := (Q₀).map (scalarMap test)
  have hD : E D = Q₀ := by
    ext i j
    change e₀ (scalarMap test (Q₀ i j)) = Q₀ i j
    simp [scalarMap, GroupScheme.GeneralLinear.globalSectionsEquiv]
    exact (e₀).apply_symm_apply _
  apply and_congr
  · have hm : E (g.val * D * g.valᵀ - D) = E g.val * Q₀ * (E g.val)ᵀ - Q₀ := by
      rw [map_sub, map_mul, map_mul, hD]
      rfl
    change OrthogonalMatrix.IsAlt (g.val * D * g.valᵀ - D) ↔
      OrthogonalMatrix.IsAlt (E g.val * Q₀ * (E g.val)ᵀ - Q₀)
    rw [← hm]
    refine ⟨fun h => h.map (e₀).toRingHom, fun h => ?_⟩
    have hr : OrthogonalMatrix.IsAlt (E.symm (E (g.val * D * g.valᵀ - D))) :=
      h.map (e₀).symm.toRingHom
    rwa [RingEquiv.symm_apply_apply] at hr
  · rw [← (e₀).injective.eq_iff, RingEquiv.map_det, map_one]
    rfl

/-- The defining representation in the coordinates of the antidiagonal form. -/
def embedding : 𝔾 ⟶ A :=
  inclusion F ≫ (GroupScheme.GeneralLinear.reindexIso (order n) R).hom ≫
    ((A).innerIso ((gl).symm S)).hom

theorem closed : IsClosedSubgroup (embedding F n) := by
  let := connectedSpace_charZero (Fin n) F
  let := (isConnectedReductive_generalLinear F (Fin N)).smooth
  have : Mono (embedding F n).hom.hom := by
    simp only [embedding, Grp.comp_hom_hom]
    infer_instance
  exact HomImage.isClosedSubgroup_of_mono _

theorem embedding_val (x : test ⟶ (𝔾).X) :
    gl (x ≫ (embedding F n).hom.hom) =
      coordinates F n (GroupScheme.GeneralLinear.glRingEquiv e₀ (pointMatrix F test x)) := by
  simp only [embedding, Grp.comp_hom_hom, ← Category.assoc]
  rw [comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  apply congrArg (MulAut.conj S)
  change GroupScheme.GeneralLinear.glRingEquiv e₀
    (GroupScheme.GeneralLinear.pointsEquiv (Fin N) R test _) = _
  rw [GroupScheme.GeneralLinear.pointsEquiv_reindexIso, pointsEquiv_inclusion]
  rfl

theorem mem_range (x : test ⟶ (A).X) :
    x ∈ (SubgroupFunctor.range (embedding F n)).carrier test ↔ gl x ∈ points .oddSO n F := by
  rw [SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    rw [embedding_val, ← field_mem]
    exact ⟨y, rfl⟩
  · intro h
    let c := (GroupScheme.GeneralLinear.glRingEquiv (n := ι) e₀).trans (coordinates F n)
    obtain ⟨g, hg⟩ := c.surjective (gl x)
    rw [← hg] at h
    obtain ⟨y, rfl⟩ := (field_mem F n g).mpr h
    refine ⟨y, (gl).injective ?_⟩
    rw [embedding_val]
    exact hg

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- The rational point topology agrees with the subgroup topology in the
antidiagonal matrix model. -/
def equiv :
    letI := rationalPointTopology F (𝔾).X
    RationalPoint F (𝔾).X ≃ₜ* points .oddSO n F := by
  letI : IsAffine (A).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
  letI := rationalPointTopology F (A).X
  letI := rationalPointTopology F (𝔾).X
  exact (rationalPointSubgroupHomeomorph F (SubgroupFunctor.range (embedding F n))
    (embedding F n) ⟨(closed F n).mono_overHom, rfl⟩ (closed F n)).trans
      (Aubert.General.GroupTransport.subgroupEquiv
        (GroupScheme.GeneralLinear.rationalPointsMatrixHomeomorph (F := F) N)
        (mem_range F n))

theorem equiv_val (x : test ⟶ (𝔾).X) :
    (equiv F n x).val = gl (x ≫ (embedding F n).hom.hom) := rfl

open scoped Langlands.PadicField.CanonicalLocalField

/-- The p-adic connected rational realization of split odd SO, in every rank. -/
def realization {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (m : ℕ) :
    CoTempered.RationalRealization K.Carrier (points .oddSO m K.Carrier) := by
  letI := padic_charZero K
  exact ⟨chart K.Carrier m, equiv K.Carrier m⟩

end Langlands.Endoscopy.SplitBC.OddOrthogonal
