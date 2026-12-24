import Langlands.Endoscopy.Weighted.FacetUnramified
import Langlands.Endoscopy.Weighted.PinnedWordSign
import Langlands.Endoscopy.Weighted.PinnedLiftGalois

/-! # Galois action on the vectors of a pinned chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

namespace PinnedData

variable (C : PinnedData R P)

/-- The coboundary of the conjugator, read in the split chart. -/
def cocycle (σ : Gal(K/F)) : Lie.AffinePoints (extG C.G) K :=
  (Lie.affineBaseChangeEquiv F K C.G K).symm (C.g⁻¹ * (σ • C.g))

theorem smul_g (σ : Gal(K/F)) :
    σ • C.g = C.g * Lie.affineBaseChangeEquiv F K C.G K (C.cocycle σ) := by
  rw [cocycle, MulEquiv.apply_symm_apply, mul_inv_cancel_left]

theorem smul_adjoint (σ : Gal(K/F)) (y : Additive (lieKernel (extG C.G) K)) :
    σ • adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K y) =
      adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K
        (adjoint (extG C.G) K (C.cocycle σ) (Lie.baseChangeGaloisEquiv F K C.G σ y))) := by
  change lieKernelMapLinear C.G σ.toAlgHom _ = _
  rw [adjoint_naturality]
  change adjoint C.G K (σ • C.g) _ = _
  rw [smul_g, map_mul, Module.End.mul_apply, Lie.kernelBaseChangeLinearEquiv_adjoint,
    Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply]

end PinnedData

/-- Coefficient transport of split points as a monoid map. -/
def pointHom {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] (σ : Gal(K/F)) :
    Lie.AffinePoints (extG M) K →* Lie.AffinePoints (extG M) K :=
  ((Lie.affineBaseChangeEquiv F K M K).symm.toMonoidHom.comp (Lie.affineMap M σ.toAlgHom)).comp
    (Lie.affineBaseChangeEquiv F K M K).toMonoidHom

theorem pointHom_apply {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (σ : Gal(K/F)) (g : Lie.AffinePoints (extG M) K) :
    pointHom σ g = KostantGalois.point σ g := rfl

namespace PinnedData

variable (C : PinnedData R P)

/-- The permutation of simple roots induced by a pinning-preserving automorphism. -/
def simplePerm (σ : Gal(K/F)) (h : KostantGalois.PreservesPinning σ C.p) :
    C.p.base.support ≃ C.p.base.support :=
  (C.p.galoisAction σ).indexEquiv.subtypeEquiv (fun i => h.based i)

theorem simplePerm_val (σ : Gal(K/F)) (h : KostantGalois.PreservesPinning σ C.p)
    (a : C.p.base.support) :
    (C.simplePerm σ h a).val = (C.p.galoisAction σ).indexEquiv a.val := rfl

theorem point_word (hL : PinnedLiftGaloisStatement.{u})
    (hW : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    (σ : Gal(K/F)) (h : KostantGalois.PreservesPinning σ C.p) (l : List C.p.base.support) :
    KostantGalois.point σ (l.map C.m.simpleLift).prod =
      ((l.map (C.simplePerm σ h)).map C.m.simpleLift).prod := by
  rw [← pointHom_apply, map_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left (fun a _ => ?_)
  exact hL C.p C.m hW σ h a

theorem galois_vector (hL : PinnedLiftGaloisStatement.{u})
    (hW : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    (σ : Gal(K/F)) (h : KostantGalois.PreservesPinning σ C.p)
    (l : List C.p.base.support) (j : C.p.base.support) :
    Lie.baseChangeGaloisEquiv F K C.G σ
        (adjoint (extG C.G) K (l.map C.m.simpleLift).prod (C.p.pinning.rootVector j)) =
      adjoint (extG C.G) K ((l.map (C.simplePerm σ h)).map C.m.simpleLift).prod
        (C.p.pinning.rootVector (C.simplePerm σ h j)) := by
  rw [KostantGalois.adjoint_point, C.point_word hL hW σ h l]
  exact congrArg _ (h.simple j)

end PinnedData


end Langlands.Endoscopy.Weighted.Facet
