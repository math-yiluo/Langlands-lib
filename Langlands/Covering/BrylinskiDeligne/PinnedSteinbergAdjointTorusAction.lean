import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergTorusAction
import Langlands.GroupScheme.Adjoint.ActionFaithfulness
import Langlands.GroupScheme.Adjoint.InnerAction
import Langlands.GroupScheme.Adjoint.SplitTorus
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.Torus.PositiveMultipleLift

/-! # The adjoint torus action on the pinned Steinberg group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupTheory

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G A : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G) {q : G ⟶ A}
  {T_ad : CommGroupScheme (Spec (CommRingCat.of k))} {j : T_ad.toGrp ⟶ A}
  {τ : p.torus ⟶ T_ad} (h : IsAdjointSplitTorusImage q p.inclusion j τ)

local instance : p.rootDatum.IsReduced := p.isReduced

variable {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k)

include M in
private theorem rootCharValue_eq_one_of_central (a : p.rootIndex)
    {U : Over (Spec (CommRingCat.of k))} (t : U ⟶ p.torus.X)
    (ht : t ≫ p.inclusion.hom.hom ∈ (center G).carrier U) :
    VectorGroup.charValue (p.rootDatum.root a) U t = 1 := by
  let x := p.chevalleyRootParametrization M a
  have hc := commute_of_mem_center ht (x.point U 1)
  have he : (t ≫ p.inclusion.hom.hom) * x.point U 1 * (t ≫ p.inclusion.hom.hom)⁻¹ =
      x.point U (VectorGroup.charValue (p.rootDatum.root a) U t * 1) :=
    x.torus_equivariant U t 1
  rw [hc.eq, mul_inv_cancel_right, mul_one] at he
  exact (x.point_injective U he).symm

include h M in
private theorem adjointRoot_killsKernel (a : p.rootIndex) :
    kernelι (CommGroupScheme.groupHom τ) ≫
      CommGroupScheme.groupHom (p.rootDatum.root a) = 0 := by
  let τG := CommGroupScheme.groupHom τ
  let U := (kernel τG).X
  let t : U ⟶ p.torus.X := (kernelι τG).hom.hom
  have ht := (h.mem_range_kernel_iff U t).mp
    (SubgroupFunctor.mem_range.mpr ⟨𝟙 U, Category.id_comp _⟩)
  apply Grp.hom_ext
  change t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom = 1
  apply (Gm.pointsEquiv _ U).injective
  rw [map_one]
  exact Units.ext (rootCharValue_eq_one_of_central p M a t ht)

include h in
private theorem adjointTorusMap_quasiCompact :
    QuasiCompact (CommGroupScheme.groupHom τ).hom.hom.left := by
  let : IsAffineHom p.torus.X.hom := p.isSplitTorus.isAffineHom
  let : IsAffineHom T_ad.X.hom := h.targetMaximal.1.1.isAffineHom
  let : IsAffine p.torus.X.left := isAffine_of_isAffineHom p.torus.X.hom
  let : IsAffine T_ad.X.left := isAffine_of_isAffineHom T_ad.X.hom
  infer_instance

/-- The unique character on the actual adjoint torus whose pullback is the
specified pinned root. -/
def pinnedAdjointRoot (a : p.rootIndex) : characterLattice T_ad := by
  let := h.flat
  let := h.surjective
  let := adjointTorusMap_quasiCompact p h
  exact (rationalCharacters.equivCharacterLattice T_ad)
    (Additive.ofMul (FpqcHomDescent.hom (CommGroupScheme.groupHom τ)
      (CommGroupScheme.groupHom (p.rootDatum.root a)) (adjointRoot_killsKernel p h M a)))

theorem pinnedAdjointRoot_pullback (a : p.rootIndex) :
    τ ≫ pinnedAdjointRoot p h M a = p.rootDatum.root a := by
  let := h.flat
  let := h.surjective
  let := adjointTorusMap_quasiCompact p h
  exact FpqcHomDescent.fac (CommGroupScheme.groupHom τ)
    (CommGroupScheme.groupHom (p.rootDatum.root a)) (adjointRoot_killsKernel p h M a)

include h in
private theorem pinnedAdjointTorus_characterPullback_injective :
    Function.Injective (fun χ : characterLattice T_ad => τ ≫ χ) := by
  let := h.flat
  let := h.surjective
  let : Epi (CommGroupScheme.groupHom τ).hom.hom.left := Flat.epi_of_flat_of_surjective _
  let : Epi (CommGroupScheme.groupHom τ).hom.hom := Over.epi_of_epi_left _
  let : Epi (CommGroupScheme.groupHom τ) :=
    (Grp.forget (Over (Spec (CommRingCat.of k)))).epi_of_epi_map
      (inferInstanceAs (Epi (CommGroupScheme.groupHom τ).hom.hom))
  exact characterRestrict_injective_of_epi (CommGroupScheme.groupHom τ)

/-- The descended roots give the required additive identities on the adjoint torus. -/
theorem pinnedAdjointRoot_isRootLabelling (r : SteinbergRank) :
    (chevalleySteinbergData D r).IsRootLabelling (pinnedAdjointRoot p h M) := by
  let f := characterRestrict (CommGroupScheme.groupHom τ)
  have hf (a : p.rootIndex) : f (pinnedAdjointRoot p h M a) = p.rootDatum.root a :=
    pinnedAdjointRoot_pullback p h M a
  have hp := chevalleySteinbergData_isRootLabelling D r
  constructor
  · intro a
    apply pinnedAdjointTorus_characterPullback_injective p h
    change f _ = f _
    rw [map_neg, hf, hf]
    exact hp.1 a
  · intro hr a b hab term hterm
    apply pinnedAdjointTorus_characterPullback_injective p h
    change f _ = f _
    rw [map_add, map_nsmul, map_nsmul, hf, hf, hf]
    exact hp.2 hr a b hab term hterm

/-- Evaluation at adjoint torus points gives compatible root scalars, including for
points outside the image on rational points of the original torus. -/
def pinnedAdjointTorusRootCharacters (r : SteinbergRank) :
    rationalPoints T_ad.toGrp →* (chevalleySteinbergData D r).rootCharacters k where
  toFun t := (chevalleySteinbergData D r).labelledCharacter
    (pinnedAdjointRoot_isRootLabelling p h M r)
    ((MonoidHom.eval t).toAdditive.comp rationalCharacterEvalHom)
  map_one' := Subtype.ext (funext fun a => (rationalCharacterEval (pinnedAdjointRoot p h M a)).map_one)
  map_mul' t s := Subtype.ext (funext fun a =>
    (rationalCharacterEval (pinnedAdjointRoot p h M a)).map_mul t s)

@[simp]
theorem pinnedAdjointTorusRootCharacters_apply (r : SteinbergRank)
    (t : rationalPoints T_ad.toGrp) (a : p.rootIndex) :
    (pinnedAdjointTorusRootCharacters p h M r t : p.rootIndex → kˣ) a =
      rationalCharacterEval (pinnedAdjointRoot p h M a) t :=
  rfl

/-- The compatible root scalars restrict to the scalars of the original torus action. -/
theorem pinnedAdjointTorusRootCharacters_map (r : SteinbergRank) (t : rationalPoints p.torus.toGrp) :
    pinnedAdjointTorusRootCharacters p h M r (rationalPoints.map (CommGroupScheme.groupHom τ) t) =
      pinnedTorusRootCharacters p (D := D) r t := by
  apply Subtype.ext
  funext a
  simp only [pinnedAdjointTorusRootCharacters_apply, pinnedTorusRootCharacters_apply,
    ← rationalCharacterEval_characterRestrict]
  exact congrArg (fun χ => rationalCharacterEval χ t) (pinnedAdjointRoot_pullback p h M a)

/-- The adjoint torus acts on the Steinberg group through its descended root characters. -/
def pinnedSteinbergAdjointTorusAction (r : SteinbergRank) :
    rationalPoints T_ad.toGrp →* MulAut (SteinbergGroup k (chevalleySteinbergData D r)) :=
  (SteinbergGroup.characterAction _).comp (pinnedAdjointTorusRootCharacters p h M r)

/-- The induced action on the quotient imposing multiplicativity of the torus words. -/
def pinnedTorusDefectAdjointTorusAction (r : SteinbergRank) :
    rationalPoints T_ad.toGrp →* MulAut (TorusDefectQuotient k (chevalleySteinbergData D r)) :=
  (TorusDefectQuotient.characterAction _).comp (pinnedAdjointTorusRootCharacters p h M r)

/-- Pulling the adjoint torus action back gives the original Steinberg torus action. -/
theorem pinnedSteinbergAdjointTorusAction_map (r : SteinbergRank) (t : rationalPoints p.torus.toGrp) :
    pinnedSteinbergAdjointTorusAction p h M r (rationalPoints.map (CommGroupScheme.groupHom τ) t) =
      pinnedSteinbergTorusAction p (D := D) r t := by
  simp only [pinnedSteinbergAdjointTorusAction, pinnedSteinbergTorusAction, MonoidHom.comp_apply,
    pinnedAdjointTorusRootCharacters_map]

/-- Pulling the quotient action back gives the original action on the torus-defect quotient. -/
theorem pinnedTorusDefectAdjointTorusAction_map (r : SteinbergRank)
    (t : rationalPoints p.torus.toGrp) :
    pinnedTorusDefectAdjointTorusAction p h M r (rationalPoints.map (CommGroupScheme.groupHom τ) t) =
      pinnedTorusDefectTorusAction p (D := D) r t := by
  simp only [pinnedTorusDefectAdjointTorusAction, pinnedTorusDefectTorusAction, MonoidHom.comp_apply,
    pinnedAdjointTorusRootCharacters_map]

/-- On every test scheme, the inner action of an adjoint torus point on a root
point scales its coordinate by the value of the descended root. -/
theorem pinnedAdjointAction_rootPoint (a : p.rootIndex) (U : Over (Spec (CommRingCat.of k)))
    (t : U ⟶ T_ad.X) (c : Γ(U.left, ⊤)) :
    h.isAdjointQuotient.innerAction.act (t ≫ j.hom.hom)
        ((p.chevalleyRootParametrization M a).point U c) =
      (p.chevalleyRootParametrization M a).point U
        (VectorGroup.charValue (pinnedAdjointRoot p h M a) U t * c) := by
  let := h.flat
  let := h.surjective
  apply AutomorphicAction.hom_ext_of_flat_surjective_local_lift (CommGroupScheme.groupHom τ) t
  intro V b s hs
  have hsquare := congrArg (fun f : p.torus.toGrp ⟶ A => f.hom.hom) h.comp_eq
  change (CommGroupScheme.groupHom τ).hom.hom ≫ j.hom.hom =
    p.inclusion.hom.hom ≫ q.hom.hom at hsquare
  have hq : b ≫ t ≫ j.hom.hom = (s ≫ p.inclusion.hom.hom) ≫ q.hom.hom := by
    rw [← Category.assoc, hs, Category.assoc, hsquare, Category.assoc]
  have hχ : VectorGroup.charValue (pinnedAdjointRoot p h M a) V (b ≫ t) =
      VectorGroup.charValue (p.rootDatum.root a) V s := by
    rw [hs, VectorGroup.charValue, VectorGroup.charValue, ← comp_groupHom_comp,
      pinnedAdjointRoot_pullback]
  rw [AutomorphicAction.naturality, hq, SplitPinning.RootParametrization.point_comp,
    h.isAdjointQuotient.innerAction_act_lift,
    SplitPinning.RootParametrization.point_comp, map_mul, ← VectorGroup.charValue_comp, hχ]
  exact (p.chevalleyRootParametrization M a).torus_equivariant V s (b.left.appTop c)

/-- The adjoint inner automorphism on rational points, restricted to the adjoint torus. -/
def pinnedAdjointTorusPointsAction :
    rationalPoints T_ad.toGrp →* MulAut (rationalPoints G) :=
  (h.isAdjointQuotient.innerAction.pointsAction (Over.mk (𝟙 (Spec (CommRingCat.of k))))).comp
    (rationalPoints.map j)

/-- On signed rational root points the inner automorphism has the same scaling formula. -/
theorem pinnedAdjointTorusPointsAction_root (t : rationalPoints T_ad.toGrp)
    (a : p.rootIndex) (s : k) :
    pinnedAdjointTorusPointsAction p h t (pinnedSteinbergRoot p M a s) =
      pinnedSteinbergRoot p M a
        ((rationalCharacterEval (pinnedAdjointRoot p h M a) t : k) * s) := by
  let ε : k := ((D.toChevalleyData.steinbergSign a : ℤ) : k)
  have he := pinnedAdjointAction_rootPoint p h M a (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    t (LinkedRootParametrization.secMap k (ε * s))
  rw [LinkedRootParametrization.charValue_base,
    ← map_mul (LinkedRootParametrization.secMap k) _ (ε * s)] at he
  simp only [pinnedAdjointTorusPointsAction, MonoidHom.comp_apply,
    AutomorphicAction.pointsAction_apply, rationalPoints.map_apply,
    pinnedSteinbergRoot_eq_rationalPoint, SplitPinning.RootParametrization.rationalPoint]
  rw [mul_left_comm ε]
  exact he

/-- The Steinberg projection intertwines the adjoint torus action with the inner action. -/
theorem pinnedSteinbergProjection_adjointTorusAction (r : SteinbergRank)
    (t : rationalPoints T_ad.toGrp) (g : SteinbergGroup k (chevalleySteinbergData D r)) :
    pinnedSteinbergProjection p M r (pinnedSteinbergAdjointTorusAction p h M r t g) =
      pinnedAdjointTorusPointsAction p h t (pinnedSteinbergProjection p M r g) := by
  let π := pinnedSteinbergProjection p M r
  have he : π.comp (pinnedSteinbergAdjointTorusAction p h M r t).toMonoidHom =
      (pinnedAdjointTorusPointsAction p h t).toMonoidHom.comp π := by
    refine SteinbergGroup.hom_ext _ fun a s => ?_
    simp only [π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pinnedSteinbergAdjointTorusAction,
      SteinbergGroup.characterAction_rootGenerator, pinnedAdjointTorusRootCharacters_apply,
      pinnedSteinbergProjection_rootGenerator]
    exact (pinnedAdjointTorusPointsAction_root p h M t a s).symm
  exact DFunLike.congr_fun he g

/-- The projection from the torus-defect quotient is also equivariant. -/
theorem pinnedTorusDefectProjection_adjointTorusAction (r : SteinbergRank)
    (t : rationalPoints T_ad.toGrp) (g : TorusDefectQuotient k (chevalleySteinbergData D r)) :
    pinnedTorusDefectProjection p M r (pinnedTorusDefectAdjointTorusAction p h M r t g) =
      pinnedAdjointTorusPointsAction p h t (pinnedTorusDefectProjection p M r g) := by
  let π := pinnedTorusDefectProjection p M r
  have he : π.comp (pinnedTorusDefectAdjointTorusAction p h M r t).toMonoidHom =
      (pinnedAdjointTorusPointsAction p h t).toMonoidHom.comp π := by
    refine TorusDefectQuotient.hom_ext _ fun a s => ?_
    simp only [π, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      pinnedTorusDefectAdjointTorusAction, TorusDefectQuotient.characterAction_rootGenerator,
      pinnedAdjointTorusRootCharacters_apply, pinnedTorusDefectProjection_rootGenerator]
    exact (pinnedAdjointTorusPointsAction_root p h M t a s).symm
  exact DFunLike.congr_fun he g

/-- For a universal central extension, the adjoint torus action agrees with the
unique lift of the inner action on rational points. -/
theorem pinnedSteinbergAdjointTorusAction_eq_liftAut (r : SteinbergRank)
    (hu : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection p M r))
    (t : rationalPoints T_ad.toGrp) :
    pinnedSteinbergAdjointTorusAction p h M r t =
      hu.liftAut (pinnedAdjointTorusPointsAction p h t) :=
  hu.liftAut_unique _ _ (pinnedSteinbergProjection_adjointTorusAction p h M r t)

end Langlands.Covering.BrylinskiDeligne
