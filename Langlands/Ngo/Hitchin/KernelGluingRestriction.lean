import Langlands.Ngo.Hitchin.KernelGluingGlobal

/-! # Restriction of kernel pairs to the prescribed formal discs -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.KernelGluing

attribute [local instance] TwistBaseChange.action

variable {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω] {X : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] {t : Spec (.of Ω) ⟶ Spec (.of k)}
  [SmoothOfRelativeDimension 1 (Over.mk (projection X (Over.mk t))).hom]
  [IsSeparated (Over.mk (projection X (Over.mk t))).hom]
  {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)
  [IsAffineHom J.toGrp.X.hom] [IsAffineHom H.toGrp.X.hom]
  [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]
  (V : (family X (Over.mk t)).left.Opens) (hV : IsIso ((CommGroupScheme.baseChange V.ι).map j))
  (S : Finset (Over.mk t ⟶ X)) (hS : ∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V)
  (d : S → FormalDisc X t) (hd : ∀ x, (d x).point = x.val.left) (A : CommAlgCat.{u} Ω)

local instance affineFamily : IsAffineHom ((GroupScheme.baseChange (famMap X t A)).obj J.toGrp).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom J.toGrp.X.hom›

local instance affineTarget : IsAffineHom ((Over.pullback (famMap X t A)).obj H.X).hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ ‹IsAffineHom H.toGrp.X.hom›

include hV hS hd in
/-- Two kernel pairs are isomorphic if their restrictions at every mark are isomorphic. -/
theorem iso_of_restrict (F F' : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (φ : ∀ x, Nonempty (restrictDisc (d x) A j F ≅ restrictDisc (d x) A j F')) :
    Nonempty (F ≅ F') := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  let C := Over.mk (projection X (Over.mk t))
  have h := hom_of_restrictions C A (markSet S) (coords S d hd) (markSet_closed S)
    (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
    (Z := (Over.pullback (famMap X t A)).obj H.X)
    (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X)
    (isIso_orbit_of j A _ (isIso_away j V S hS A hV))
    (fun p => isIso_orbit_of j A _ (isIso_at j V S hS A d hd hV p))
    (W := fun p => Over.mk ((d (markOf S p)).familyMap A)) (atIso S A d hd)
    F F' (fun p => φ (markOf S p))
  exact ⟨(Groupoid.isoEquivHom _ _).symm h.some⟩

include hV hS hd in
/-- Every family of kernel pairs on the prescribed discs comes from a global pair. -/
theorem exists_restrict (M : ∀ x, DiscPairs (d x) A j) :
    ∃ F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A),
      ∀ x, Nonempty (restrictDisc (d x) A j F ≅ M x) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  let C := Over.mk (projection X (Over.mk t))
  obtain ⟨F, hF⟩ := exists_of_restrictions C A (markSet S) (coords S d hd) (markSet_closed S)
    (G := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp)
    (Z := (Over.pullback (famMap X t A)).obj H.X)
    (1 : 𝟙_ (Over _) ⟶ ((GroupScheme.baseChange (famMap X t A)).obj H.toGrp).X)
    (fun p => isIso_orbit_of j A _ (isIso_at j V S hS A d hd hV p))
    (W := fun p => Over.mk ((d (markOf S p)).familyMap A)) (atIso S A d hd)
    (fun p => M (markOf S p))
  refine ⟨F, fun x => ?_⟩
  have h : Nonempty (restrictDisc (d (markOf S ⟨markPoint X t x.val, mem_markSet S x.val x.2⟩)) A j F ≅
      M (markOf S ⟨markPoint X t x.val, mem_markSet S x.val x.2⟩)) := hF _
  rwa [markOf_mark] at h

end Langlands.Ngo.Hitchin.KernelGluing
