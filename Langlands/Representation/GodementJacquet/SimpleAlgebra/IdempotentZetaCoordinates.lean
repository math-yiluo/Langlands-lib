import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient

/-! # The two diagonal corner coordinates of an idempotent parabolic -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.Brauer Langlands.HarmonicAnalysis
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer

variable (F : Type*) [Field F] {B : Type*} [Ring B] [Algebra F B] {e : B}

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)

private theorem corner_fixed (he : IsIdempotentElem e) (a : he.Corner) :
    e * a.val = a.val ∧ a.val * e = a.val :=
  (Subsemigroup.mem_corner_iff he).mp a.property

private theorem complement_annihilates (he : IsIdempotentElem e) (a : he.Corner) :
    (1 - e) * a.val = 0 ∧ a.val * (1 - e) = 0 := by
  obtain ⟨hleft, hright⟩ := corner_fixed he a
  simp [sub_mul, mul_sub, hleft, hright]

private theorem idempotent_annihilates (he : IsIdempotentElem e) (d : he.one_sub.Corner) :
    e * d.val = 0 ∧ d.val * e = 0 := by
  simpa only [sub_sub_cancel] using complement_annihilates he.one_sub d

private theorem corner_mul_complement (he : IsIdempotentElem e)
    (a : he.Corner) (d : he.one_sub.Corner) : a.val * d.val = 0 := by
  calc
    a.val * d.val = (a.val * e) * d.val := by rw [(corner_fixed he a).2]
    _ = 0 := by rw [mul_assoc, (idempotent_annihilates he d).1, mul_zero]

private theorem complement_mul_corner (he : IsIdempotentElem e)
    (a : he.Corner) (d : he.one_sub.Corner) : d.val * a.val = 0 := by
  calc
    d.val * a.val = d.val * (e * a.val) := by rw [(corner_fixed he a).1]
    _ = 0 := by rw [← mul_assoc, (idempotent_annihilates he d).2, zero_mul]

/-- The diagonal Levi algebra is the product of the two corner algebras. -/
def diagonalCornerEquiv (he : IsIdempotentElem e) : (he.Corner × he.one_sub.Corner) ≃ₐ[F] Levi where
  toFun x := ⟨x.1.val + x.2.val, (mem_centralizer_singleton_iff F).mpr (by
    rw [mul_add, add_mul, (corner_fixed he x.1).1, (corner_fixed he x.1).2,
      (idempotent_annihilates he x.2).1, (idempotent_annihilates he x.2).2])⟩
  invFun x := (toCorner he x.val, toCorner he.one_sub x.val)
  left_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · change e * (x.1.val + x.2.val) * e = x.1.val
      rw [mul_add, (corner_fixed he x.1).1, (idempotent_annihilates he x.2).1, add_zero,
        (corner_fixed he x.1).2]
    · change (1 - e) * (x.1.val + x.2.val) * (1 - e) = x.2.val
      rw [mul_add, (complement_annihilates he x.1).1, (corner_fixed he.one_sub x.2).1,
        zero_add, (corner_fixed he.one_sub x.2).2]
  right_inv x := by
    apply Subtype.ext
    exact diagonalProjection_of_commute (F := F) he
      ((mem_centralizer_singleton_iff F).mp x.property)
  map_add' x y := by
    apply Subtype.ext
    change (x.1.val + y.1.val) + (x.2.val + y.2.val) =
      (x.1.val + x.2.val) + (y.1.val + y.2.val)
    abel
  map_mul' x y := by
    apply Subtype.ext
    change x.1.val * y.1.val + x.2.val * y.2.val =
      (x.1.val + x.2.val) * (y.1.val + y.2.val)
    rw [add_mul, mul_add, mul_add, corner_mul_complement he x.1 y.2,
      complement_mul_corner he y.1 x.2, add_zero, zero_add]
  commutes' t := by
    apply Subtype.ext
    change cornerInclusion F he (algebraMap F he.Corner t) +
      cornerInclusion F he.one_sub (algebraMap F he.one_sub.Corner t) = algebraMap F B t
    rw [cornerInclusion_algebraMap, cornerInclusion_algebraMap, ← smul_add, add_sub_cancel,
      Algebra.smul_def, mul_one]

@[simp] theorem diagonalCornerEquiv_apply_val (he : IsIdempotentElem e)
    (x : he.Corner × he.one_sub.Corner) :
    (diagonalCornerEquiv F he x).val = x.1.val + x.2.val := rfl

@[simp] theorem diagonalCornerEquiv_symm_fst_val (he : IsIdempotentElem e) (x : Levi) :
    ((diagonalCornerEquiv F he).symm x).1.val = e * x.val * e := rfl

@[simp] theorem diagonalCornerEquiv_symm_snd_val (he : IsIdempotentElem e) (x : Levi) :
    ((diagonalCornerEquiv F he).symm x).2.val = (1 - e) * x.val * (1 - e) := rfl

/-- The unit of the centralizer attached to a pair of units of the two corners. -/
def diagonalCornerUnitsEquiv (he : IsIdempotentElem e) :
    (he.Corner)ˣ × (he.one_sub.Corner)ˣ ≃* Leviˣ :=
  MulEquiv.prodUnits.symm.trans (Units.mapEquiv (diagonalCornerEquiv F he).toMulEquiv)

@[simp] theorem diagonalCornerUnitsEquiv_apply_val (he : IsIdempotentElem e)
    (x : (he.Corner)ˣ × (he.one_sub.Corner)ˣ) :
    (diagonalCornerUnitsEquiv F he x).val.val = x.1.val.val + x.2.val.val := rfl

section Topology

variable [TopologicalSpace F] [TopologicalSpace B] [IsModuleTopology F B]
variable (he : IsIdempotentElem e)
variable [TopologicalSpace he.Corner] [IsModuleTopology F he.Corner]
variable [TopologicalSpace he.one_sub.Corner] [IsModuleTopology F he.one_sub.Corner]

/-- The diagonal algebra equivalence is an additive homeomorphism for the module topologies. -/
def diagonalCornerHomeomorph : (he.Corner × he.one_sub.Corner) ≃ₜ+ Levi :=
  haveI : IsModuleTopology F Levi := isModuleTopology_submodule (Levi).toSubmodule
  linearEquivToContinuousAddEquiv (diagonalCornerEquiv F he).toLinearEquiv

/-- The identification of the Levi units with the two corner unit groups is topological. -/
def diagonalCornerUnitsHomeomorph : (he.Corner)ˣ × (he.one_sub.Corner)ˣ ≃ₜ* Leviˣ where
  toMulEquiv := diagonalCornerUnitsEquiv F he
  continuous_toFun :=
    ((diagonalCornerHomeomorph F he).continuous.units_map
      (diagonalCornerEquiv F he).toMonoidHom).comp Homeomorph.prodUnits.symm.continuous
  continuous_invFun :=
    Homeomorph.prodUnits.continuous.comp
      ((diagonalCornerHomeomorph F he).symm.continuous.units_map
        (diagonalCornerEquiv F he).symm.toMonoidHom)

end Topology

end Langlands.GodementJacquet.SimpleAlgebra
