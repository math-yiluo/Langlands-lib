import Langlands.Stabilization.Local.FiniteEpsilon

/-! # Evaluation of the finite epsilon tensor on auxiliary rows -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.FiniteEpsilon

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey Family
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

private theorem compactValue (aux : AlmostAuxiliaryRestriction.{0})
    (d : S.Point) (i : ↥V) (x : S.allowed i) :
    almostAuxiliaryValue ((S.C i).E.levi (d.e i)).pair (d.p i) (S.compact i x) =
      c d i x :=
  (aux ((S.C i).E.levi (d.e i)).pair (d.p i)).1 ((S.A i).L.constant S.laws x.val)

private theorem productValue (d : S.Point)
    (u : ∀ i, (sourceChart (S.A i).levi.X).almost.Q) :
    transfer d (PiTensorProduct.tprod ℂ u) =
      ∏ i, almostAuxiliaryValue ((S.C i).E.levi (d.e i)).pair (d.p i) (u i) := by
  rw [transfer, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply]

private theorem constantsValue (aux : AlmostAuxiliaryRestriction.{0})
    (d : S.Point) (f : S.Test) :
    transfer d (S.constants (PiTensorProduct.tprod ℂ f)) = ∏ i, c d i (f i) := by
  rw [Family.constants, PiTensorProduct.map_tprod, productValue]
  exact Finset.prod_congr rfl (fun i _ => compactValue aux d i (f i))

private theorem summand (aux : AlmostAuxiliaryRestriction.{0})
    (d : S.Point) (i : ↥V) (f : S.Test) :
    transfer d (S.h i (PiTensorProduct.tprod ℂ f)) =
      defect d i (f i) * ∏ j ∈ Finset.univ.erase i, c d j (f j) := by
  rw [Family.h, PiTensorProduct.map_tprod, productValue,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  apply congrArg (defect d i (f i) * ·)
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  exact compactValue aux d j (f j)

private theorem factor (aux : AlmostAuxiliaryRestriction.{0})
    (d : S.Point) (s : S.Multipliers) (key : Key s) (i : ↥V) (x : S.Source) :
    transfer d (S.h i x) = value d s i * transfer d (S.constants x) := by
  have e : (transfer d).comp (S.h i) =
      value d s i • (transfer d).comp S.constants := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro f
    change transfer d (S.h i (PiTensorProduct.tprod ℂ f)) =
      value d s i * transfer d (S.constants (PiTensorProduct.tprod ℂ f))
    have hi : defect d i (f i) = value d s i * c d i (f i) :=
      (key i).2 (d.e i) (d.p i) (f i)
    rw [summand aux, constantsValue aux, hi, mul_assoc,
      Finset.mul_prod_erase _ (fun j => c d j (f j)) (Finset.mem_univ i)]
  exact DFunLike.congr_fun e x

theorem finiteEpsilon : Statement := by
  intro aux F _ _ G M _ _ _ _ D E R V S d
  refine ⟨constantsValue aux d, summand aux d, ?_⟩
  intro s key
  refine ⟨factor aux d s key, ?_⟩
  intro x
  rw [Family.total, LinearMap.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => factor aux d s key i x)

end Langlands.Stabilization.Local.FiniteEpsilon
