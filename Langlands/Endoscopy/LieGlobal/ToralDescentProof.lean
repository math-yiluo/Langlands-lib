import Langlands.Endoscopy.LieGlobal.ToralDescent
import Langlands.GroupScheme.Lie.RegularTorusDescent
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.HomScheme.KernelCorrection

/-! # Torus centralizers at a field projection and at the adeles -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]

theorem HasToralCentralizer.commute [NumberField k] {X : Additive (lieKernel G k)}
    (hX : HasToralCentralizer X) (a b : adelicLieStabilizer X) : a * b = b * a := by
  obtain ⟨C, i, hi, hC⟩ := hX
  let : IsCommMonObj C.X := hC.isCommMonObj
  have h (x : adelicLieStabilizer X) :
      x.val.val ∈ (SubgroupFunctor.range i).carrier
        ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Adeles k)))) := by
    rw [hi.2, Lie.mem_elementCentralizer_adjoint_iff]
    exact x.property
  obtain ⟨a', ha⟩ := SubgroupFunctor.mem_range.mp (h a)
  obtain ⟨b', hb⟩ := SubgroupFunctor.mem_range.mp (h b)
  apply Subtype.ext
  apply Subtype.ext
  change a.val.val * b.val.val = b.val.val * a.val.val
  rw [← ha, ← hb, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm a' b']

local notation "G'" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

/-- Descent for a conjugate under an arbitrary automorphism after scalar extension. -/
theorem toralCentralizer_of_extension [LocallyOfFiniteType G.X.hom]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom]
    (X : Additive (lieKernel G k)) (e : G' ≅ G')
    (h : HasToralCentralizer (Lie.targetMapLinear e.hom K
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G X.toMul)))) :
    HasToralCentralizer X := by
  obtain ⟨T, j, hj, hT⟩ := h
  obtain ⟨C, i, hi, hclosed⟩ := Lie.elementCentralizer_isClosedRepresentable G X.toMul
  let : IsAffineHom C.X.hom := hclosed.isAffineHom
  have hiK := Lie.elementCentralizer_isRepresentedBy_baseChange (K := K) X.toMul i hi
  have hj' := hj.comp_iso e.symm
  change SubgroupFunctor.IsRepresentedBy
    ((Lie.elementCentralizer (G') (Lie.targetMap e.hom K
      (Lie.kernelFieldExtension (K := K) G X.toMul))).comap e.hom) (j ≫ e.inv) at hj'
  rw [Lie.elementCentralizer_comap_iso] at hj'
  exact ⟨C, i, hi, IsTorus.of_baseChange (K := K)
    (IsTorus.of_iso (hiK.isoOfIsRepresentedBy hj') hT)⟩

set_option maxHeartbeats 800000 in
theorem toralDescent : ToralDescentStatement.{u} := by
  intro k K _ _ _ _ G _ _ H _ π X g h
  let t := (Lie.affineBaseChangeEquiv k K G K).symm (Lie.affineMap G π g)
  let s := HomScheme.basePointOfAffine H t
  have ht : H.constantPoint s ((algSpec (CommRingCat.of K)).obj
      (op (CommAlgCat.of (CommRingCat.of K) K))) = t := by
    dsimp only [s]
    rw [HomScheme.constantPoint_basePointOfAffine,
      show Algebra.ofId (CommRingCat.of K) K = AlgHom.id _ _ from Subsingleton.elim _ _,
      Lie.affineMap_id]
  suffices hX : HasToralCentralizer X from ⟨hX, hX.commute⟩
  apply toralCentralizer_of_extension (K := K) X (H.innerIso s)
  rw [Lie.targetMapLinear_innerIso, ht]
  unfold projectedConjugate projectedLie at h
  rw [adjoint_naturality, Lie.lieKernelMapLinear_base] at h
  convert h using 1
  apply (Lie.kernelBaseChangeLinearEquiv k K G K).injective
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, LinearEquiv.apply_symm_apply]
  dsimp only [t]
  rw [MulEquiv.apply_symm_apply]
  congr 1
  exact (Lie.kernelBaseChangeLinearEquiv k K G K).apply_symm_apply _

end Langlands.Endoscopy.LieGlobal
