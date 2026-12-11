import Langlands.BaseChange.Unitary.SimilitudeRadicalCayley
import Langlands.HarmonicAnalysis.GradedTriangularModulus
import Langlands.Group.GL.LocalFieldTopology
import Langlands.AllField.HarmonicAnalysis.PadicScalarHaarScalingProof
import Langlands.BaseChange.Unitary.SimilitudeElementaryTrace

/-!
# The Haar modulus of a diagonal similitude on a standard radical

For a diagonal similitude `t` normalizing a standard radical `N` of a similitude model, the
Haar modulus of conjugation by `t` on `N` equals its modulus on the skew-adjoint radical. Its
square is the modulus on the first step of the block height filtration, which is the product of
the normalized absolute values `|t_{w,i} / t_{w,j}|_w` over the entries above the block
diagonal. For a positive elementary parameter this identifies the elementary trace density with
`rootDensity`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology
open scoped NNReal

namespace Langlands.BaseChange.Unitary

open GeneralLinear (BlockShape)
open Langlands.Algebra Langlands.HarmonicAnalysis

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  (P : StandardLeviShape C.unitary)

section SkewScalar

theorem ringEquivCast_apply_eq {a b : C.unitary.W} (h : a = b) (f : ∀ w, C.unitary.B w) :
    RingEquiv.cast (R := C.unitary.B) h (f a) = f b := by
  subst h
  rfl

/-- On a factor fixed by the index involution, the conjugation is not the identity. -/
theorem exists_conj_ne (w : C.unitary.W) (h : C.unitary.bar w = w) :
    ∃ y : C.unitary.B w,
      ((RingEquiv.cast (R := C.unitary.B) h.symm).trans (C.unitary.c w)) y ≠ y := by
  by_contra hall
  push Not at hall
  have h2 := (C.unitary.unramified w h).1
  have hle : Module.finrank (fixedField
      ((RingEquiv.cast (R := C.unitary.B) h.symm).trans (C.unitary.c w))) (C.unitary.B w) ≤ 1 := by
    refine finrank_le_one (1 : C.unitary.B w) fun y => ⟨⟨y, hall y⟩, ?_⟩
    change y * 1 = y
    exact mul_one y
  omega

/-- An auxiliary linear order on the finite index set. -/
@[instance_reducible]
def indexOrder : LinearOrder C.unitary.W :=
  LinearOrder.lift' (Finite.equivFin C.unitary.W) (Finite.equivFin C.unitary.W).injective

open Classical in
/-- An element whose difference with its conjugate is invertible. -/
def skewSeed (w : C.unitary.W) : C.unitary.B w :=
  letI := C.indexOrder
  if h : C.unitary.bar w = w then (C.exists_conj_ne w h).choose
  else if w < C.unitary.bar w then 1 else 0

/-- A coefficient vector `δ` with `δ̄ = -δ` and all components nonzero. -/
def skewScalar (w : C.unitary.W) : C.unitary.B w :=
  C.skewSeed w - C.unitary.c w (C.skewSeed (C.unitary.bar w))

theorem skewScalar_conj (w : C.unitary.W) :
    C.unitary.c w (C.skewScalar (C.unitary.bar w)) = -C.skewScalar w := by
  rw [skewScalar, skewScalar, map_sub, C.unitary.c_involutive C.skewSeed w, neg_sub]

theorem skewScalar_ne_zero (w : C.unitary.W) : C.skewScalar w ≠ 0 := by
  classical
  let _ := C.indexOrder
  by_cases h : C.unitary.bar w = w
  · have hy := (C.exists_conj_ne w h).choose_spec
    have hs : C.skewSeed w = (C.exists_conj_ne w h).choose := by
      rw [skewSeed, dite_eq_left h]
    have hb : C.skewSeed (C.unitary.bar w) =
        RingEquiv.cast (R := C.unitary.B) h.symm (C.skewSeed w) :=
      (C.ringEquivCast_apply_eq h.symm C.skewSeed).symm
    rw [skewScalar, hb, hs, sub_ne_zero]
    exact fun he => hy he.symm
  · have hbb : C.unitary.bar (C.unitary.bar w) ≠ C.unitary.bar w := by
      rw [C.unitary.bar_involutive w]
      exact Ne.symm h
    have hs : C.skewSeed w = if w < C.unitary.bar w then 1 else 0 := by
      rw [skewSeed, dite_eq_right h]
    have hs' : C.skewSeed (C.unitary.bar w) = if C.unitary.bar w < w then 1 else 0 := by
      rw [skewSeed, dite_eq_right hbb, C.unitary.bar_involutive w]
    rw [skewScalar, hs, hs']
    rcases lt_or_gt_of_ne (Ne.symm h) with hlt | hlt
    · rw [ite_eq_left hlt, ite_eq_right (lt_asymm hlt), map_zero, sub_zero]
      exact one_ne_zero
    · rw [ite_eq_right (lt_asymm hlt), ite_eq_left hlt, map_one, zero_sub]
      exact neg_ne_zero.mpr one_ne_zero

/-- The scalar matrix of `δ`. -/
def skewMatrix : C.unitary.R := fun w => Matrix.scalar (Fin n) (C.skewScalar w)

/-- The scalar matrix of `δ⁻¹`. -/
def skewMatrixInv : C.unitary.R := fun w => Matrix.scalar (Fin n) (C.skewScalar w)⁻¹

theorem skewMatrix_mul_apply (x : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    (C.skewMatrix * x) w i j = C.skewScalar w * x w i j := by
  change (Matrix.scalar (Fin n) (C.skewScalar w) * x w) i j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_mul]

theorem skewMatrixInv_mul_apply (x : C.unitary.R) (w : C.unitary.W) (i j : Fin n) :
    (C.skewMatrixInv * x) w i j = (C.skewScalar w)⁻¹ * x w i j := by
  change (Matrix.scalar (Fin n) (C.skewScalar w)⁻¹ * x w) i j = _
  rw [Matrix.scalar_apply, Matrix.diagonal_mul]

theorem skewMatrix_commute (x : C.unitary.R) : C.skewMatrix * x = x * C.skewMatrix := by
  funext w
  exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

theorem skewMatrixInv_commute (x : C.unitary.R) : C.skewMatrixInv * x = x * C.skewMatrixInv := by
  funext w
  exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

theorem skewMatrixInv_mul_skewMatrix_mul (x : C.unitary.R) :
    C.skewMatrixInv * (C.skewMatrix * x) = x := by
  funext w i j
  rw [skewMatrixInv_mul_apply, skewMatrix_mul_apply, ← mul_assoc,
    inv_mul_cancel₀ (C.skewScalar_ne_zero w), one_mul]

theorem skewMatrix_mul_skewMatrixInv_mul (x : C.unitary.R) :
    C.skewMatrix * (C.skewMatrixInv * x) = x := by
  funext w i j
  rw [skewMatrix_mul_apply, skewMatrixInv_mul_apply, ← mul_assoc,
    mul_inv_cancel₀ (C.skewScalar_ne_zero w), one_mul]

theorem involution_skewMatrix : C.unitary.involution C.skewMatrix = -C.skewMatrix := by
  funext w i j
  rw [C.involution_apply_entry]
  change C.unitary.c w (Matrix.scalar (Fin n) (C.skewScalar (C.unitary.bar w)) j.rev i.rev) =
    -(Matrix.scalar (Fin n) (C.skewScalar w) i j)
  rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, skewScalar_conj]
  · rw [ite_eq_right (fun he => hij (Fin.rev_injective he).symm), ite_eq_right hij, map_zero, neg_zero]

theorem involution_skewMatrixInv : C.unitary.involution C.skewMatrixInv = -C.skewMatrixInv := by
  funext w i j
  rw [C.involution_apply_entry]
  change C.unitary.c w (Matrix.scalar (Fin n) (C.skewScalar (C.unitary.bar w))⁻¹ j.rev i.rev) =
    -(Matrix.scalar (Fin n) (C.skewScalar w)⁻¹ i j)
  rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, map_inv₀, skewScalar_conj, inv_neg]
  · rw [ite_eq_right (fun he => hij (Fin.rev_injective he).symm), ite_eq_right hij, map_zero, neg_zero]

end SkewScalar

section Doubling

/-- The self-adjoint elements of the first step of the block height filtration. -/
def symRadical : AddSubgroup C.unitary.R where
  carrier := {x | x ∈ C.addRadicalFiltration P 1 ∧ C.unitary.involution x = x}
  zero_mem' := ⟨zero_mem _, C.unitary.involution.apply_zero⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨add_mem hx hy, by rw [C.unitary.involution.apply_add, hx', hy']⟩
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨neg_mem hx, by rw [involution_neg, hx']⟩

theorem skewMatrix_mul_mem_radicalFiltration {k : ℕ} {x : C.unitary.R}
    (hx : x ∈ C.addRadicalFiltration P k) : C.skewMatrix * x ∈ C.addRadicalFiltration P k :=
  (C.mem_radicalFiltration P).mpr fun w i j h => by
    rw [skewMatrix_mul_apply, (C.mem_radicalFiltration P).mp hx w i j h, mul_zero]

theorem skewMatrixInv_mul_mem_radicalFiltration {k : ℕ} {x : C.unitary.R}
    (hx : x ∈ C.addRadicalFiltration P k) : C.skewMatrixInv * x ∈ C.addRadicalFiltration P k :=
  (C.mem_radicalFiltration P).mpr fun w i j h => by
    rw [skewMatrixInv_mul_apply, (C.mem_radicalFiltration P).mp hx w i j h, mul_zero]

theorem skewMatrix_mul_mem_antiRadical {x : C.unitary.R} (hx : x ∈ C.symRadical P) :
    C.skewMatrix * x ∈ C.antiRadical P :=
  ⟨C.skewMatrix_mul_mem_radicalFiltration P hx.1, by
    rw [C.unitary.involution.apply_mul, hx.2, involution_skewMatrix, mul_neg,
      C.skewMatrix_commute]⟩

theorem skewMatrixInv_mul_mem_symRadical {x : C.unitary.R} (hx : x ∈ C.antiRadical P) :
    C.skewMatrixInv * x ∈ C.symRadical P :=
  ⟨C.skewMatrixInv_mul_mem_radicalFiltration P hx.1, by
    rw [C.unitary.involution.apply_mul, hx.2, involution_skewMatrixInv, neg_mul_neg,
      C.skewMatrixInv_commute]⟩

theorem continuous_mul_left (a : C.unitary.R) : Continuous fun x : C.unitary.R => a * x :=
  continuous_const.mul continuous_id

/-- Multiplication by `δ` identifies the self-adjoint and skew-adjoint radicals. -/
def symAntiEquiv : C.symRadical P ≃ₜ+ C.antiRadical P where
  toFun x := ⟨C.skewMatrix * x, C.skewMatrix_mul_mem_antiRadical P x.2⟩
  invFun y := ⟨C.skewMatrixInv * y, C.skewMatrixInv_mul_mem_symRadical P y.2⟩
  left_inv x := Subtype.ext (C.skewMatrixInv_mul_skewMatrix_mul x)
  right_inv y := Subtype.ext (C.skewMatrix_mul_skewMatrixInv_mul y)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  continuous_toFun := ((C.continuous_mul_left _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((C.continuous_mul_left _).comp continuous_subtype_val).subtype_mk _

/-- Conjugation by a similitude on an additive subgroup stable under it and its inverse. -/
def subgroupConj (V : AddSubgroup C.unitary.R) (t : C.G)
    (hV : ∀ x ∈ V, C.unitConj (C.matrixUnit t) x ∈ V)
    (hV' : ∀ x ∈ V, C.unitConj (C.matrixUnit t⁻¹) x ∈ V) : V ≃ₜ+ V where
  toFun x := ⟨C.unitConj (C.matrixUnit t) x, hV x x.2⟩
  invFun x := ⟨C.unitConj (C.matrixUnit t⁻¹) x, hV' x x.2⟩
  left_inv x := Subtype.ext (by
    change C.unitConj (C.matrixUnit t⁻¹) (C.unitConj (C.matrixUnit t) x) = x
    rw [map_inv, unitConj_inv_unitConj])
  right_inv x := Subtype.ext (by
    change C.unitConj (C.matrixUnit t) (C.unitConj (C.matrixUnit t⁻¹) x) = x
    rw [map_inv, unitConj_unitConj_inv])
  map_add' x y := Subtype.ext (map_add _ _ _)
  continuous_toFun := ((C.continuous_unitConj _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((C.continuous_unitConj _).comp continuous_subtype_val).subtype_mk _

theorem unitConj_mem_symRadical_of_mem_T {t : C.G} (ht : t ∈ C.T) {x : C.unitary.R}
    (hx : x ∈ C.symRadical P) : C.unitConj (C.matrixUnit t) x ∈ C.symRadical P :=
  ⟨C.unitConj_mem_radicalFiltration_of_mem_T P ht hx.1, by rw [involution_unitConj, hx.2]⟩

/-- Conjugation by a diagonal similitude on the self-adjoint radical. -/
def symRadicalConj {t : C.G} (ht : t ∈ C.T) : C.symRadical P ≃ₜ+ C.symRadical P :=
  C.subgroupConj (C.symRadical P) t (fun _ hx => C.unitConj_mem_symRadical_of_mem_T P ht hx)
    (fun _ hx => C.unitConj_mem_symRadical_of_mem_T P (inv_mem ht) hx)

/-- Conjugation by a diagonal similitude on the first filtration step. -/
def radicalFiltrationConj {t : C.G} (ht : t ∈ C.T) :
    C.addRadicalFiltration P 1 ≃ₜ+ C.addRadicalFiltration P 1 :=
  C.subgroupConj (C.addRadicalFiltration P 1) t
    (fun _ hx => C.unitConj_mem_radicalFiltration_of_mem_T P ht hx)
    (fun _ hx => C.unitConj_mem_radicalFiltration_of_mem_T P (inv_mem ht) hx)

theorem antiRadicalConj_symAntiEquiv {t : C.G} (ht : t ∈ C.T) (x : C.symRadical P) :
    C.antiRadicalConj P ht (C.symAntiEquiv P x) = C.symAntiEquiv P (C.symRadicalConj P ht x) := by
  apply Subtype.ext
  change C.unitConj (C.matrixUnit t) (C.skewMatrix * x) =
    C.skewMatrix * C.unitConj (C.matrixUnit t) x
  rw [unitConj_apply, unitConj_apply, ← mul_assoc, ← C.skewMatrix_commute, mul_assoc, mul_assoc,
    mul_assoc]

theorem smul_mem_radicalFiltration (q : ℚ) {k : ℕ} {x : C.unitary.R}
    (hx : x ∈ C.addRadicalFiltration P k) : q • x ∈ C.addRadicalFiltration P k :=
  (C.mem_radicalFiltration P).mpr fun w i j h => by
    change q • x w i j = 0
    rw [(C.mem_radicalFiltration P).mp hx w i j h, smul_zero]

theorem involution_smul (q : ℚ) (x : C.unitary.R) :
    C.unitary.involution (q • x) = q • C.unitary.involution x :=
  C.unitary.involution.apply_smul q x

theorem continuous_rat_smul (q : ℚ) : Continuous fun x : C.unitary.R => q • x := by
  have h : (fun x : C.unitary.R => q • x) = fun x => algebraMap ℚ C.unitary.R q * x :=
    funext fun x => Algebra.smul_def q x
  rw [h]
  exact C.continuous_mul_left _

/-- The first filtration step splits into skew-adjoint and self-adjoint parts. -/
def antiSymEquiv : C.antiRadical P × C.symRadical P ≃ₜ+ C.addRadicalFiltration P 1 where
  toFun p := ⟨(p.1 : C.unitary.R) + p.2, add_mem p.1.2.1 p.2.2.1⟩
  invFun x := (⟨(1 / 2 : ℚ) • ((x : C.unitary.R) - C.unitary.involution x),
      C.smul_mem_radicalFiltration P _ (sub_mem x.2 (C.involution_mem_radicalFiltration P x.2)),
      by rw [involution_smul, map_sub C.unitary.involution.linear, ← smul_neg, neg_sub,
           C.unitary.involution.apply_apply]⟩,
    ⟨(1 / 2 : ℚ) • ((x : C.unitary.R) + C.unitary.involution x),
      C.smul_mem_radicalFiltration P _ (add_mem x.2 (C.involution_mem_radicalFiltration P x.2)),
      by rw [involution_smul, C.unitary.involution.apply_add, C.unitary.involution.apply_apply,
           add_comm]⟩)
  left_inv p := by
    obtain ⟨⟨a, ha⟩, ⟨s, hs⟩⟩ := p
    apply Prod.ext <;> apply Subtype.ext
    · change (1 / 2 : ℚ) • (a + s - C.unitary.involution (a + s)) = a
      rw [C.unitary.involution.apply_add, ha.2, hs.2]
      module
    · change (1 / 2 : ℚ) • (a + s + C.unitary.involution (a + s)) = s
      rw [C.unitary.involution.apply_add, ha.2, hs.2]
      module
  right_inv x := by
    apply Subtype.ext
    change (1 / 2 : ℚ) • ((x : C.unitary.R) - C.unitary.involution x) +
      (1 / 2 : ℚ) • ((x : C.unitary.R) + C.unitary.involution x) = x
    module
  map_add' p q := Subtype.ext (by
    change ((p.1 : C.unitary.R) + q.1) + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2)
    abel)
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact ((C.continuous_rat_smul _).comp (continuous_subtype_val.sub
        (C.unitary.continuous_involution.comp continuous_subtype_val))).subtype_mk _
    · exact ((C.continuous_rat_smul _).comp (continuous_subtype_val.add
        (C.unitary.continuous_involution.comp continuous_subtype_val))).subtype_mk _

theorem radicalFiltrationConj_antiSymEquiv {t : C.G} (ht : t ∈ C.T)
    (p : C.antiRadical P × C.symRadical P) :
    C.radicalFiltrationConj P ht (C.antiSymEquiv P p) =
      C.antiSymEquiv P (C.antiRadicalConj P ht p.1, C.symRadicalConj P ht p.2) :=
  Subtype.ext (map_add _ _ _)

end Doubling

section Topology

/-- The matrix product algebra is locally compact. -/
theorem locallyCompactSpace_R : LocallyCompactSpace C.unitary.R :=
  inferInstanceAs (LocallyCompactSpace (∀ w : C.unitary.W, Fin n → Fin n → C.unitary.B w))

/-- The matrix product algebra is second countable. -/
theorem secondCountableTopology_R : SecondCountableTopology C.unitary.R := by
  have (w : C.unitary.W) : SecondCountableTopology (C.unitary.B w) :=
    LocalFieldTopology.secondCountableTopology (C.unitary.B w)
  exact inferInstanceAs
    (SecondCountableTopology (∀ w : C.unitary.W, Fin n → Fin n → C.unitary.B w))

theorem continuous_entry (w : C.unitary.W) (i j : Fin n) :
    Continuous fun x : C.unitary.R => x w i j :=
  (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply w))

theorem isClosed_radicalFiltration (k : ℕ) :
    IsClosed (C.addRadicalFiltration P k : Set C.unitary.R) := by
  have h : (C.addRadicalFiltration P k : Set C.unitary.R) = ⋂ w, ⋂ i, ⋂ j,
      {x : C.unitary.R | ((P.blocks w).coordinateBlock j : ℕ) <
        (P.blocks w).coordinateBlock i + k → x w i j = 0} := by
    ext x
    simp only [SetLike.mem_coe, mem_radicalFiltration, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  refine isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter fun j => ?_
  by_cases hc : ((P.blocks w).coordinateBlock j : ℕ) < (P.blocks w).coordinateBlock i + k
  · simp only [hc, true_imp_iff]
    exact isClosed_eq (C.continuous_entry w i j) continuous_const
  · simp only [hc, false_imp_iff, Set.ofPred_true]
    exact isClosed_univ

theorem isClosed_antiRadical : IsClosed (C.antiRadical P : Set C.unitary.R) :=
  (C.isClosed_radicalFiltration P 1).inter
    (isClosed_eq C.unitary.continuous_involution continuous_neg)

theorem isClosed_heightPiece (k : ℕ) : IsClosed (C.heightPiece P k : Set C.unitary.R) :=
  (C.isClosed_antiRadical P).inter (isClosed_eq (C.continuous_heightMask P k) continuous_id)

attribute [local instance] locallyCompactSpace_R secondCountableTopology_R

local instance (k : ℕ) : LocallyCompactSpace (C.heightPiece P k) :=
  (C.isClosed_heightPiece P k).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance : LocallyCompactSpace (C.antiRadical P) :=
  (C.isClosed_antiRadical P).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance (k : ℕ) : SecondCountableTopology (C.heightPiece P k) :=
  haveI := C.secondCountableTopology_R
  TopologicalSpace.Subtype.secondCountableTopology _

local instance : SecondCountableTopology (C.antiRadical P) :=
  haveI := C.secondCountableTopology_R
  TopologicalSpace.Subtype.secondCountableTopology _

local instance (k : ℕ) : MeasurableSpace (C.heightPiece P k) := borel _

local instance (k : ℕ) : BorelSpace (C.heightPiece P k) := ⟨rfl⟩

local instance : MeasurableSpace (C.antiRadical P) := borel _

local instance : BorelSpace (C.antiRadical P) := ⟨rfl⟩

theorem isClosed_symRadical : IsClosed (C.symRadical P : Set C.unitary.R) :=
  (C.isClosed_radicalFiltration P 1).inter
    (isClosed_eq C.unitary.continuous_involution continuous_id)

local instance : LocallyCompactSpace (C.symRadical P) :=
  (C.isClosed_symRadical P).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance : SecondCountableTopology (C.symRadical P) :=
  haveI := C.secondCountableTopology_R
  TopologicalSpace.Subtype.secondCountableTopology _

local instance : MeasurableSpace (C.symRadical P) := borel _

local instance : BorelSpace (C.symRadical P) := ⟨rfl⟩

local instance : LocallyCompactSpace (C.addRadicalFiltration P 1) :=
  (C.isClosed_radicalFiltration P 1).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance : SecondCountableTopology (C.addRadicalFiltration P 1) :=
  haveI := C.secondCountableTopology_R
  TopologicalSpace.Subtype.secondCountableTopology _

local instance : MeasurableSpace (C.addRadicalFiltration P 1) := borel _

local instance : BorelSpace (C.addRadicalFiltration P 1) := ⟨rfl⟩

/-- **Doubling.** The Haar modulus of conjugation by a diagonal similitude on the first
filtration step is the square of its Haar modulus on the skew-adjoint radical. -/
theorem addEquivAddHaarChar_radicalFiltrationConj {t : C.G} (ht : t ∈ C.T) :
    addEquivAddHaarChar (C.radicalFiltrationConj P ht) =
      addEquivAddHaarChar (C.antiRadicalConj P ht) ^ 2 := by
  rw [addEquivAddHaarChar_eq_mul_of_prod (C.antiSymEquiv P) _ _ _
      (C.radicalFiltrationConj_antiSymEquiv P ht),
    addEquivAddHaarChar_eq_of_transport (C.symAntiEquiv P) _ _ (C.antiRadicalConj_symAntiEquiv P ht),
    sq]

local instance (w : C.unitary.W) : SecondCountableTopology (C.unitary.B w) :=
  LocalFieldTopology.secondCountableTopology (C.unitary.B w)

local instance (w : C.unitary.W) : MeasurableSpace (C.unitary.B w) := borel _

local instance (w : C.unitary.W) : BorelSpace (C.unitary.B w) := ⟨rfl⟩

/-- Left multiplication by a unit of a component field. -/
def unitMulLeft (w : C.unitary.W) (a : (C.unitary.B w)ˣ) : C.unitary.B w ≃ₜ+ C.unitary.B w where
  toFun x := a * x
  invFun x := (a⁻¹ : (C.unitary.B w)ˣ) * x
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := mul_add _ _ _
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- The Haar modulus of left multiplication by a unit is its normalized absolute value. -/
theorem addEquivAddHaarChar_unitMulLeft (w : C.unitary.W) (a : (C.unitary.B w)ˣ) :
    addEquivAddHaarChar (C.unitMulLeft w a) = (C.unitary.localData w).normalizedAbsUnits a := by
  apply addEquivAddHaarChar_eq_of_smul_map (Measure.addHaar : Measure (C.unitary.B w))
  change _ • (Measure.addHaar : Measure (C.unitary.B w)).map (fun x => (a : C.unitary.B w) * x) = _
  rw [Langlands.AllField.HarmonicAnalysis.padicScalarHaarScaling (C.unitary.B w)
      (C.unitary.localData w) Measure.addHaar a, smul_smul,
    mul_inv_cancel₀ ((C.unitary.localData w).normalizedAbsUnits a).ne_zero, one_smul]

theorem matrixUnit_mul_inv_apply_diag {t : C.G} (ht : t ∈ C.T) (w : C.unitary.W) (i : Fin n) :
    (C.matrixUnit t : C.unitary.R) w i i * (C.matrixUnit t⁻¹ : C.unitary.R) w i i = 1 := by
  have h := C.mul_mul_apply_of_diag (a := (C.matrixUnit t : C.unitary.R))
    (b := (C.matrixUnit t⁻¹ : C.unitary.R)) (fun w i j h => C.matrixUnit_apply_of_mem_T ht w h)
    (fun w i j h => C.matrixUnit_apply_of_mem_T (inv_mem ht) w h) 1 w i i
  have h1 : (C.matrixUnit t : C.unitary.R) * 1 * (C.matrixUnit t⁻¹ : C.unitary.R) = 1 := by
    rw [mul_one, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  rw [h1] at h
  simpa [Matrix.one_apply_eq] using h.symm

/-- A diagonal entry of a diagonal similitude, as a unit of its component field. -/
def diagEntryUnit {t : C.G} (ht : t ∈ C.T) (w : C.unitary.W) (i : Fin n) : (C.unitary.B w)ˣ :=
  ⟨(C.matrixUnit t : C.unitary.R) w i i, (C.matrixUnit t⁻¹ : C.unitary.R) w i i,
    C.matrixUnit_mul_inv_apply_diag ht w i, by
      have h := C.matrixUnit_mul_inv_apply_diag (inv_mem ht) w i
      rwa [inv_inv] at h⟩

/-- The entries strictly above the block diagonal: coordinates of the first filtration step. -/
abbrev radicalEntries : Type _ :=
  {q : (Σ _ : C.unitary.W, Fin n × Fin n) //
    ((P.blocks q.1).coordinateBlock q.2.1 : ℕ) < (P.blocks q.1).coordinateBlock q.2.2}

local instance : Fintype C.unitary.W := Fintype.ofFinite _

/-- Entry coordinates on the first filtration step. -/
def radicalEntryEquiv :
    (∀ q : C.radicalEntries P, C.unitary.B q.1.1) ≃ₜ+ C.addRadicalFiltration P 1 where
  toFun f := ⟨fun w i j =>
      if h : ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
        f ⟨⟨w, i, j⟩, h⟩ else 0,
    (C.mem_radicalFiltration P).mpr fun w i j h =>
      dite_eq_right_iff.mpr fun h' => absurd h' (by omega)⟩
  invFun x q := (x : C.unitary.R) q.1.1 q.1.2.1 q.1.2.2
  left_inv f := by
    funext q
    obtain ⟨⟨w, i, j⟩, h⟩ := q
    simp only [h, ↓reduceDIte]
  right_inv x := by
    apply Subtype.ext
    funext w i j
    by_cases h : ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact ((C.mem_radicalFiltration P).mp x.2 w i j (by omega)).symm
  map_add' f g := by
    apply Subtype.ext
    funext w i j
    simp only [AddSubgroup.coe_add]
    change _ = (_ : C.unitary.B w) + _
    by_cases h : ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j
    · simp only [h, ↓reduceDIte, Pi.add_apply]
    · simp only [h, ↓reduceDIte, add_zero]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun w => continuous_matrix fun i j => ?_) _
    by_cases h : ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j
    · simp only [h, ↓reduceDIte]
      exact continuous_apply _
    · simp only [h, ↓reduceDIte]
      exact continuous_const
  continuous_invFun :=
    continuous_pi fun q => (C.continuous_entry q.1.1 q.1.2.1 q.1.2.2).comp continuous_subtype_val

theorem radicalEntryEquiv_apply_of_lt (f : ∀ q : C.radicalEntries P, C.unitary.B q.1.1)
    {w : C.unitary.W} {i j : Fin n}
    (h : ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j) :
    (C.radicalEntryEquiv P f : C.unitary.R) w i j = f ⟨⟨w, i, j⟩, h⟩ :=
  dite_eq_left h

theorem radicalEntryEquiv_apply_of_not_lt (f : ∀ q : C.radicalEntries P, C.unitary.B q.1.1)
    {w : C.unitary.W} {i j : Fin n}
    (h : ¬((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j) :
    (C.radicalEntryEquiv P f : C.unitary.R) w i j = 0 :=
  dite_eq_right h

/-- The scalar by which a diagonal similitude acts on a radical entry. -/
def radicalEntryUnit {t : C.G} (ht : t ∈ C.T) (q : C.radicalEntries P) :
    (C.unitary.B q.1.1)ˣ :=
  C.diagEntryUnit ht q.1.1 q.1.2.1 * (C.diagEntryUnit ht q.1.1 q.1.2.2)⁻¹

theorem radicalFiltrationConj_radicalEntryEquiv {t : C.G} (ht : t ∈ C.T)
    (f : ∀ q : C.radicalEntries P, C.unitary.B q.1.1) :
    C.radicalFiltrationConj P ht (C.radicalEntryEquiv P f) =
      C.radicalEntryEquiv P (fun q => C.unitMulLeft q.1.1 (C.radicalEntryUnit P ht q) (f q)) := by
  apply Subtype.ext
  funext w i j
  change C.unitConj (C.matrixUnit t) (C.radicalEntryEquiv P f : C.unitary.R) w i j =
    (C.radicalEntryEquiv P _ : C.unitary.R) w i j
  rw [C.unitConj_apply_of_mem_T ht]
  by_cases h : ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j
  · rw [C.radicalEntryEquiv_apply_of_lt P _ h, C.radicalEntryEquiv_apply_of_lt P _ h]
    change _ = ((C.matrixUnit t : C.unitary.R) w i i *
      (C.matrixUnit t⁻¹ : C.unitary.R) w j j) * f ⟨⟨w, i, j⟩, h⟩
    ring
  · rw [C.radicalEntryEquiv_apply_of_not_lt P _ h, C.radicalEntryEquiv_apply_of_not_lt P _ h,
      mul_zero, zero_mul]

/-- **Coordinates.** The Haar modulus of conjugation by a diagonal similitude on the first
filtration step is the product of the normalized absolute values of its entry scalars. -/
theorem addEquivAddHaarChar_radicalFiltrationConj_eq_prod {t : C.G} (ht : t ∈ C.T) :
    addEquivAddHaarChar (C.radicalFiltrationConj P ht) =
      ∏ q : C.radicalEntries P,
        ((C.unitary.localData q.1.1).normalizedAbsUnits (C.radicalEntryUnit P ht q) : ℝ≥0) := by
  rw [addEquivAddHaarChar_eq_prod_of_coordinates (C.radicalEntryEquiv P) _ _
    (C.radicalFiltrationConj_radicalEntryEquiv P ht)]
  exact Finset.prod_congr rfl fun q _ => C.addEquivAddHaarChar_unitMulLeft q.1.1 _

/-- **The radical modulus as a Lie algebra modulus.** The Haar modulus of conjugation by a
diagonal similitude on the standard radical equals the Haar modulus of the same conjugation on
the skew-adjoint radical. -/
theorem mulEquivHaarChar_normalizerConj_eq_antiRadical [IsTopologicalRing S] [T2Space S]
    [NeZero n] [MeasurableSpace (C.standardRadical P)] [BorelSpace (C.standardRadical P)]
    [LocallyCompactSpace (C.standardRadical P)] {t : C.G} (ht : t ∈ C.T)
    (hN : t ∈ Subgroup.normalizer (C.standardRadical P : Set C.G)) :
    mulEquivHaarChar (HaarModulus.normalizerConj (C.standardRadical P) ⟨t, hN⟩) =
      addEquivAddHaarChar (C.antiRadicalConj P ht) :=
  mulEquivHaarChar_eq_addEquivAddHaarChar_of_triangular (C.heightGrading P) (fun i => (i : ℕ))
    (C.radicalCayleyHomeomorph P) (fun g i v w h => C.heightGrading_triangular P g i v w h) _ _
    (C.radicalCayley_normalizerConj P ht hN)

theorem matrixUnit_inv_apply_diag {t : C.G} (ht : t ∈ C.T) (w : C.unitary.W) (i : Fin n) :
    (C.matrixUnit t⁻¹ : C.unitary.R) w i i = ((C.matrixUnit t : C.unitary.R) w i i)⁻¹ :=
  eq_inv_of_mul_eq_one_right (C.matrixUnit_mul_inv_apply_diag ht w i)

theorem matrixUnit_apply_diag_ne_zero {t : C.G} (ht : t ∈ C.T) (w : C.unitary.W) (i : Fin n) :
    (C.matrixUnit t : C.unitary.R) w i i ≠ 0 := fun h => by
  have h1 := C.matrixUnit_mul_inv_apply_diag ht w i
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- The normalized absolute value of the ratio of two diagonal entries of a similitude. -/
def diagEntryRatioAbs (t : C.G) (x : Σ _ : C.unitary.W, Fin n × Fin n) : ℝ :=
  (C.unitary.localData x.1).normalizedAbs
    ((C.matrixUnit t : C.unitary.R) x.1 x.2.1 x.2.1 / (C.matrixUnit t : C.unitary.R) x.1 x.2.2 x.2.2)

theorem prod_radicalEntries_eq {t : C.G} (ht : t ∈ C.T) :
    ∏ q : C.radicalEntries P,
        (((C.unitary.localData q.1.1).normalizedAbsUnits (C.radicalEntryUnit P ht q) : ℝ≥0) : ℝ) =
      ∏ w : C.unitary.W, ∏ i : Fin n, ∏ j : Fin n,
        if ((P.blocks w).coordinateBlock i : ℕ) < (P.blocks w).coordinateBlock j then
          C.diagEntryRatioAbs t ⟨w, i, j⟩ else 1 := by
  classical
  have hq (q : C.radicalEntries P) :
      (((C.unitary.localData q.1.1).normalizedAbsUnits (C.radicalEntryUnit P ht q) : ℝ≥0) : ℝ) =
        C.diagEntryRatioAbs t q.1 := by
    rw [LocalFieldData.normalizedAbsUnits_coe, diagEntryRatioAbs, div_eq_mul_inv,
      ← C.matrixUnit_inv_apply_diag ht]
    rfl
  rw [Finset.prod_congr rfl fun q _ => hq q,
    ← Finset.prod_subtype (Finset.univ.filter fun x : (Σ _ : C.unitary.W, Fin n × Fin n) =>
      ((P.blocks x.1).coordinateBlock x.2.1 : ℕ) < (P.blocks x.1).coordinateBlock x.2.2)
      (fun x => by simp) (C.diagEntryRatioAbs t),
    Finset.prod_filter, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun w _ => Fintype.prod_prod_type _

theorem normalizedAbs_eq_coe_hom (w : C.unitary.W) (x : C.unitary.B w) :
    (C.unitary.localData w).normalizedAbs x = ((C.unitary.localData w).normalizedAbsHom x : ℝ) :=
  rfl

theorem rootDensity_term_eq {π : Sˣ} (p : C.PositiveElementaryParameter π) (w : C.unitary.W)
    (i j : Fin n) :
    (if i < j then (C.unitary.localData w).normalizedAbs
        (C.linearMatrix p.t.val j j w / C.linearMatrix p.t.val i i w) else 1) =
      (if ((p.shape.blocks w).coordinateBlock i : ℕ) < (p.shape.blocks w).coordinateBlock j then
        C.diagEntryRatioAbs p.t.val ⟨w, i, j⟩ else 1)⁻¹ := by
  have ht : p.t.val ∈ C.T := p.t.property
  by_cases hcb : ((p.shape.blocks w).coordinateBlock i : ℕ) < (p.shape.blocks w).coordinateBlock j
  · have hij : i < j := lt_of_not_ge fun h =>
      absurd ((p.shape.blocks w).coordinateBlock_mono h) (not_le.mpr hcb)
    simp only [hij, hcb, ↓reduceIte, diagEntryRatioAbs, linearMatrix_apply]
    rw [normalizedAbs_eq_coe_hom, normalizedAbs_eq_coe_hom, ← NNReal.coe_inv, ← map_inv₀, inv_div]
  · simp only [hcb, ↓reduceIte, inv_one]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have heq : (p.shape.blocks w).coordinateBlock i = (p.shape.blocks w).coordinateBlock j :=
        Fin.ext (le_antisymm ((p.shape.blocks w).coordinateBlock_mono hij.le) (not_lt.mp hcb))
      have hlm : C.linearMatrix p.t.val j j w = C.linearMatrix p.t.val i i w := by
        rw [p.diagonal, p.diagonal, (p.weight_eq_iff w i j).mpr heq]
      rw [hlm, linearMatrix_apply, div_self (C.matrixUnit_apply_diag_ne_zero ht w i),
        normalizedAbs_eq_coe_hom, map_one, NNReal.coe_one]
    · simp only [hij, ↓reduceIte]

theorem rootDensity_prod_eq {π : Sˣ} (p : C.PositiveElementaryParameter π) :
    (∏ w : C.unitary.W, ∏ i : Fin n, ∏ j : Fin n, if i < j then
        (C.unitary.localData w).normalizedAbs
          (C.linearMatrix p.t.val j j w / C.linearMatrix p.t.val i i w) else 1) =
      (∏ q : C.radicalEntries p.shape, (((C.unitary.localData q.1.1).normalizedAbsUnits
        (C.radicalEntryUnit p.shape p.t.property q) : ℝ≥0) : ℝ))⁻¹ := by
  rw [C.prod_radicalEntries_eq]
  simp only [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun j _ => C.rootDensity_term_eq p w i j

/-- **The elementary trace density of an unramified unitary similitude group.** For a positive
elementary parameter `t`, the inverse Haar modulus of conjugation by `t` on the standard radical
is the square root of `∏_w ∏_{i < j} |t_{w,j} / t_{w,i}|_w`. -/
theorem elementaryTraceDensity_centralLevi [IsTopologicalRing S] [T2Space S] [NeZero n]
    {π : Sˣ} (p : C.PositiveElementaryParameter π) :
    Jacquet.elementaryTraceDensity (C.standardRadical p.shape) (C.standardLevi p.shape)
      (C.isClosed_standardRadical p.shape) (C.standardLevi_le_normalizer p.shape)
      p.centralLevi.val = p.rootDensity := by
  have ht : p.t.val ∈ C.T := p.t.property
  have hN : p.t.val ∈ Subgroup.normalizer (C.standardRadical p.shape : Set C.G) :=
    C.standardLevi_le_normalizer p.shape p.centralLevi.val.property
  let : LocallyCompactSpace (C.standardRadical p.shape) :=
    (C.isClosed_standardRadical p.shape).locallyCompactSpace
  let : MeasurableSpace (C.standardRadical p.shape) := borel _
  have : BorelSpace (C.standardRadical p.shape) := ⟨rfl⟩
  have hchar : ((HaarModulus.closedRestrictCharacter (C.standardRadical p.shape)
      (C.isClosed_standardRadical p.shape) (C.standardLevi p.shape)
      (C.standardLevi_le_normalizer p.shape) p.centralLevi.val : ℝ≥0ˣ) : ℝ≥0) =
      addEquivAddHaarChar (C.antiRadicalConj p.shape ht) :=
    C.mulEquivHaarChar_normalizerConj_eq_antiRadical p.shape ht hN
  have hsq : ((addEquivAddHaarChar (C.antiRadicalConj p.shape ht) : ℝ≥0) : ℝ) ^ 2 =
      ∏ q : C.radicalEntries p.shape, (((C.unitary.localData q.1.1).normalizedAbsUnits
        (C.radicalEntryUnit p.shape ht q) : ℝ≥0) : ℝ) := by
    rw [← NNReal.coe_pow, ← C.addEquivAddHaarChar_radicalFiltrationConj p.shape ht,
      C.addEquivAddHaarChar_radicalFiltrationConj_eq_prod p.shape ht, NNReal.coe_prod]
  rw [Jacquet.elementaryTraceDensity, Jacquet.complexCharacter_apply, hchar]
  show _ = ((Real.sqrt (∏ w : C.unitary.W, ∏ i : Fin n, ∏ j : Fin n, if i < j then
    (C.unitary.localData w).normalizedAbs
      (C.linearMatrix p.t.val j j w / C.linearMatrix p.t.val i i w) else 1) : ℝ) : ℂ)
  rw [C.rootDensity_prod_eq p, ← hsq, Real.sqrt_inv,
    Real.sqrt_sq (addEquivAddHaarChar (C.antiRadicalConj p.shape ht)).coe_nonneg,
    Complex.ofReal_inv]

end Topology

end SimilitudeModel

end Langlands.BaseChange.Unitary
