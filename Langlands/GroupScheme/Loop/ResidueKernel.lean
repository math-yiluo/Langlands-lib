import Langlands.GroupScheme.Loop.PicardKernelModel
import Langlands.GroupScheme.AffineWeilDimension
import Langlands.GroupScheme.AffineWeilRestrictionMaps

/-! # Restricting a local Picard kernel along the residue field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.PicardKernelModel

open FppfTorsor

variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] [FiniteDimensional k K]
  {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsCommMonObj J.X] [IsCommMonObj H.X]
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [Smooth H.X.hom]
  {f : J ⟶ H} (D : PicardKernelModel f)

local notation "κ" => CommRingCat.of K
local notation "T" => AffineWeil.tensorFunctor k K

attribute [local instance] PicardKernelModel.finite PicardKernelModel.comm

local instance affineGroup : IsAffine D.group.X.left := by
  have := D.affine
  exact isAffine_of_isAffineHom D.group.X.hom

/-- The local kernel over the ground field for residue field `K`. -/
def residueKernel : GroupScheme (Spec (CommRingCat.of k)) :=
  AffineWeil.groupScheme k K D.group

instance : IsAffine (D.residueKernel k).X.left := by
  unfold residueKernel
  infer_instance

instance : LocallyOfFiniteType (D.residueKernel k).X.hom := by
  unfold residueKernel
  infer_instance

instance : IsCommMonObj (D.residueKernel k).X := by
  unfold residueKernel
  infer_instance

/-- Inclusion on tensor-valued Picard classes. -/
def residueIncl (A : CommAlgCat.{u} k) : (D.residueKernel k).affinePointFunctor.obj A →*
    (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).obj ((T).obj A) :=
  (D.incl ((T).obj A)).comp (AffineWeil.pointsEquiv k K D.group A).toMonoidHom

omit [IsCommMonObj H.X] in
theorem residueIncl_natural {A B : CommAlgCat.{u} k} (i : A ⟶ B)
    (x : (D.residueKernel k).affinePointFunctor.obj A) :
    (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).map ((T).map i)
      (D.residueIncl k A x) =
        D.residueIncl k B ((D.residueKernel k).affinePointFunctor.map i x) := by
  refine (D.incl_natural ((T).obj A) ((T).map i) (AffineWeil.pointsEquiv k K D.group A x)).trans ?_
  exact congrArg (D.incl ((T).obj B)) (AffineWeil.pointsEquiv_naturality k K D.group i.hom x).symm

omit [IsCommMonObj H.X] in
theorem residueIncl_injective (A : CommAlgCat.{u} k) :
    Function.Injective (D.residueIncl k A) := by
  intro x y h
  apply (AffineWeil.pointsEquiv k K D.group A).injective
  exact D.incl_injective ((T).obj A) h

theorem residueIncl_exact (A : CommAlgCat.{u} k) :
    (D.residueIncl k A).range = (picardMap f ((T).obj A)).ker := by
  rw [← D.exact]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨AffineWeil.pointsEquiv k K D.group A y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (AffineWeil.pointsEquiv k K D.group A).surjective y
    exact ⟨z, rfl⟩

variable [Algebra.IsSeparable k K]

/-- The kernel over an algebraic closure splits as the product over embeddings. -/
def residueKernelIso (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] :
    (baseChange (Spec.algebraMap k Ω)).obj (D.residueKernel k) ≅
      GroupScheme.pi (fun τ : K →ₐ[k] Ω =>
        (baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj D.group) :=
  AffineWeil.embeddingProductIso k K Ω (fun _ => IsAlgClosed.splits _) D.group

omit [IsCommMonObj H.X] in
/-- The dimension on a single geometric factor determines the dimension over `k`. -/
theorem residueKernel_dim {Ω : Type u} [Field Ω] [Algebra k Ω] (τ : K →ₐ[k] Ω)
    (r : ℕ) (hd : topologicalKrullDim
      ((baseChange (Spec.map (CommRingCat.ofHom τ.toRingHom))).obj D.group).X.left =
        (r : WithBot ℕ∞)) :
    topologicalKrullDim (D.residueKernel k).X.left =
      ((Module.finrank k K * r : ℕ) : WithBot ℕ∞) := by
  let _ := τ.toRingHom.toAlgebra
  exact AffineWeil.dim_groupScheme k K D.group r ((AffineWeil.dim_baseChange Ω D.group).symm.trans hd)

end Langlands.GroupScheme.Loop.PicardKernelModel
