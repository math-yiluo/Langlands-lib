import Langlands.GroupScheme.Loop.PicardBoundary

/-! # A model for the kernel in the exact sequence of local Picard groups -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor

variable {K : Type u} [Field K]
  {J H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsCommMonObj J.X] [IsCommMonObj H.X]
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [Smooth J.X.hom] [Smooth H.X.hom]
  (f : J ⟶ H)

local notation "κ" => CommRingCat.of K

/-- An affine commutative group of finite type presenting the kernel
for the canonical Picard group law and extension of structure group. -/
structure PicardKernelModel where
  group : GroupScheme (Spec κ)
  comm : IsCommMonObj group.X
  affine : IsAffineHom group.X.hom
  finite : LocallyOfFiniteType group.X.hom
  presentation : KernelPresentation (picardLaw (k := κ) J)
    (mapGroupOfTwists (k := κ) twistedTorsorStatement f) group

namespace PicardKernelModel

variable {f} (D : PicardKernelModel f) (A : CommAlgCat.{u} K)

/-- The inclusion into the local Picard group on affine tests. -/
def incl : D.group.affinePointFunctor.obj A →*
    (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).obj A :=
  D.presentation.incl A

omit [IsCommMonObj H.X] in
theorem incl_injective : Function.Injective (D.incl A) :=
  D.presentation.injective A

omit [IsCommMonObj H.X] in
theorem incl_natural {B : CommAlgCat.{u} K} (i : A ⟶ B)
    (x : D.group.affinePointFunctor.obj A) :
    (Picard.functorOfTwists (k := κ) twistedTorsorStatement J).map i (D.incl A x) =
      D.incl B (D.group.affinePointFunctor.map i x) :=
  D.presentation.natural i x

theorem exact : (D.incl A).range = (picardMap f A).ker := by
  ext x
  rw [MonoidHom.mem_ker, ← map_one (picardClass A H)]
  exact D.presentation.range A x

/-- The affine group represents the kernel, on all coefficient algebras. -/
def kernelEquiv : D.group.affinePointFunctor.obj A ≃* (picardMap f A).ker :=
  (MulEquiv.ofBijective (D.incl A).rangeRestrict
    ⟨fun _ _ h => D.incl_injective A (congrArg Subtype.val h),
      (D.incl A).rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr (D.exact A))

theorem kernelEquiv_apply (x : D.group.affinePointFunctor.obj A) :
    (D.kernelEquiv A x).val = D.incl A x := rfl

variable (hf : IsIso ((baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).map f))

/-- Over each algebraically closed extension the geometric points of
the kernel are exactly the quotient of the two integral models. -/
def geometricEquiv (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] :
    let B := CommAlgCat.of K L
    letI := positiveMap_normal f hf B
    (positive (k := κ) H).obj B ⧸ (positiveMap f B).range ≃* D.group.affinePointFunctor.obj B := by
  letI := positiveMap_normal f hf (CommAlgCat.of K L)
  exact (picardBoundaryEquiv f hf (CommAlgCat.of K L)
    (fieldCosetComparison (k := κ) J L (.inl inferInstance)).surjective).trans
    (D.kernelEquiv _).symm

theorem geometricEquiv_mk (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L]
    (y : (positive (k := κ) H).obj (CommAlgCat.of K L)) :
    D.incl _ (D.geometricEquiv hf L (QuotientGroup.mk y)) =
      picardBoundary f hf (CommAlgCat.of K L) y := by
  let := positiveMap_normal f hf (CommAlgCat.of K L)
  rw [← kernelEquiv_apply]
  unfold geometricEquiv
  rw [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

include hf in
theorem exists_of_kernel [IsAlgClosed K] (h : PicardKernelStatement.{u}) :
    ∃ D : PicardKernelModel f,
      topologicalKrullDim D.group.X.left = (↑(lieColength f) : WithBot ℕ∞) := by
  obtain ⟨Q, hc, ha, ht, ⟨P⟩, hd⟩ := h K J H f hf (picardLaw (k := κ) J)
    _ (isLoopMap_mapGroupOfTwists f)
  exact ⟨⟨Q, hc, ha, ht, P⟩, hd⟩

end PicardKernelModel

end Langlands.GroupScheme.Loop
