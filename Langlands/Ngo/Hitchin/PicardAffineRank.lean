import Langlands.Ngo.Hitchin.PicardPointComponents
import Langlands.Ngo.Hitchin.NeutralKernel
import Langlands.GroupScheme.TorsorExtension
import Langlands.AbelianScheme.ChevalleyRankSemicontinuity
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! # The affine rank of the unframed Picard group -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Stacks
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AbelianScheme

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) (J : CommGroupScheme X.left)

/-- Classify a family by its image in a scheme receiving the presheaf of classes. -/
def unframedValue {G : Over (Spec (.of k))}
    (φ : picardIsoClasses X J ⟶ (schemeYoneda _).obj G)
    {T : Over (Spec (.of k))} (P : Bun X J.toGrp T) : T ⟶ G :=
  (φ.app (op T) (classOf (F := bunStack X J.toGrp)
    ((bunStackEquivalence X J.toGrp T).functor.obj P))).down

/-- A smooth commutative group representing the fppf sheaf of isomorphism classes
of torsors, with the product induced by contracted product. -/
structure UnframedPicardRepresentation where
  group : CommGroupScheme (Spec (.of k))
  smooth : Smooth group.X.hom
  classify : picardIsoClasses X J ⟶ (schemeYoneda _).obj group.X
  locallyInjective : CategoryTheory.Presheaf.IsLocallyInjective
    (Scheme.fppfTopology.over _) classify
  locallySurjective : CategoryTheory.Presheaf.IsLocallySurjective
    (Scheme.fppfTopology.over _) classify
  product : ∀ (T : Over (Spec (.of k))) (P Q : Bun X J.toGrp T),
    ∃ D : FppfTorsor.ContractedProduct P Q,
      unframedValue X J classify D.Q = unframedValue X J classify P * unframedValue X J classify Q

variable {X J} {K : CommGroupScheme X.left}

/-- The unframed point of a family of torsors. -/
abbrev UnframedPicardRepresentation.point (P : UnframedPicardRepresentation X J)
    {T : Over (Spec (.of k))} (F : Bun X J.toGrp T) : T ⟶ P.group.X :=
  unframedValue X J P.classify F

/-- Affine rank means the dimension of the smooth connected affine kernel in
Chevalley's theorem applied to the identity component of the unframed group. -/
def HasPicardAffineRank [IsAlgClosed k] (X : Over (Spec (.of k)))
    (J : CommGroupScheme X.left) (d : ℕ) : Prop :=
  ∃ (P : UnframedPicardRepresentation X J) (a : ℕ), HasChevalleyRanks P.group a d

/-- Geometric comparison data for a change of structure group. The map `forget`
removes the trivialization from a reduction. Its target is the ordinary group
kernel, which can have several components. -/
structure PicardKernelComparison (X : Over (Spec (.of k))) {J K : CommGroupScheme X.left}
    (j : J ⟶ K) (P : UnframedPicardRepresentation X J) (Q : UnframedPicardRepresentation X K)
    (R : PicardKernelRepresentation X j) where
  extend : P.group.toGrp ⟶ Q.group.toGrp
  extend_point : ∀ (T : Over (Spec (.of k))) (F : Bun X J.toGrp T) (H : Bun X K.toGrp T),
    FppfTorsor.Along ((GroupScheme.baseChange (family X T).hom).map
      (CommGroupScheme.groupHom j)) F H → P.point F ≫ extend.hom.hom = Q.point H
  properNeutral : ∃ (A : GroupScheme (Spec (.of k))) (i : A ⟶ Q.group.toGrp),
    IsRelativeIdentityComponent Q.group.toGrp i ∧ IsProper A.X.hom
  affineKernel : IsAffineHom (kernel extend).X.hom
  smoothKernel : ∃ n : ℕ, SmoothOfRelativeDimension n (kernel extend).X.hom
  forget : R.group.toGrp ⟶ kernel extend
  forget_point : ∀ (T : Over (Spec (.of k))) (F : picardKernelFiber X j T),
    R.point F ≫ forget.hom.hom ≫ (kernelι extend).hom.hom =
      P.point (PicardKernelRepresentation.underlying F)
  etale : Etale forget.hom.hom.left

/-- The rank comparison of §4.9.3, conditional on geometric comparison data.
For the specified unframed group the affine rank equals the stack-kernel dimension. -/
def PicardAffineRankComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Over (Spec (.of k)))
    (J K : CommGroupScheme X.left) (j : J ⟶ K) (P : UnframedPicardRepresentation X J)
    (Q : UnframedPicardRepresentation X K) (R : PicardKernelRepresentation X j),
    PicardKernelComparison X j P Q R → ∀ d : ℕ,
      HasGlobalDefect X j d ↔ ∃ a : ℕ, HasChevalleyRanks P.group a d

end Langlands.Ngo.Hitchin
