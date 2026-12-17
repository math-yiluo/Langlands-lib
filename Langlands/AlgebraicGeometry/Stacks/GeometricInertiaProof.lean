import Langlands.AlgebraicGeometry.Stacks.GeometricInertia
import Langlands.AlgebraicGeometry.AlgebraicSpace.ConnectedFibreTargetAtlas
import Langlands.AlgebraicGeometry.AlgebraicSpace.EtaleQuasiFinite
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceFilteredRingPointProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.TupleOrbitBasics
import Langlands.AlgebraicGeometry.ClosedRationalPoints

/-! # Finiteness of geometric arrows via an étale presentation -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Stacks
namespace GeometricInertia

open AlgebraicSpace

private lemma compact_atlas {S : Scheme.{u}} [IsAffine S] {A : AlgebraicSpace S}
    (hq : IsQuasiCompactMorphism (structuralMorphism A)) : IsQuasiCompact A := by
  obtain ⟨U, a, hc, ha, hs⟩ := hq (Over.mk (𝟙 S)) (inferInstanceAs (IsAffine S)) (𝟙 _)
  let e := asIso (Limits.pullback.fst (hom (structuralMorphism A)) (𝟙 _))
  exact ⟨U, a ≫ e.hom, ha.comp_iso e, hs.comp_iso e, hc⟩

variable {K : Type u} [Field K] [IsAlgClosed K]

local notation "B" => Spec (CommRingCat.of K)
local notation "I" => Over.mk (𝟙 B)

/-- Rational points landing in a quasi-compact image in an étale scheme are finite. -/
private lemma finite_image {Z V : Over B} [CompactSpace Z.left] [Etale V.hom] (v : Z ⟶ V) :
    (Set.range (fun t : I ⟶ Z => t ≫ v)).Finite := by
  have := locallyQuasiFinite_of_etale V.hom
  have hd := V.hom.isDiscrete_preimage_singleton (IsLocalRing.closedPoint K)
  rw [show V.hom ⁻¹' {IsLocalRing.closedPoint K} = Set.univ from
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _] at hd
  have : DiscreteTopology V.left := isDiscrete_univ_iff.mp hd
  let f : (I ⟶ V) → V.left := fun t => t.left (IsLocalRing.closedPoint K)
  have hf : Function.Injective f := fun x y h => Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq V.hom (Over.w x) (Over.w y) h)
  apply ((isCompact_range v.left.continuous).finite_of_discrete.preimage hf.injOn).subset
  rintro _ ⟨t, rfl⟩
  exact ⟨t.left (IsLocalRing.closedPoint K), rfl⟩

/-- An injection on geometric sections into a presheaf with a chart étale over
the field gives finiteness when the source admits a quasi-compact chart. -/
private lemma finite_sections {H G : Presheaf B} {U V : Over B}
    (a : (schemeYoneda B).obj U ⟶ H) (ha : IsEtale a) (hs : IsSurjective a)
    [CompactSpace U.left] (b : (schemeYoneda B).obj V ⟶ G)
    (hb : IsEtale b) (ht : IsSurjective b) [Etale V.hom]
    (i : H ⟶ G) (hi : Function.Injective (i.app (op I))) : Finite (H.obj (op I)) := by
  let hr := hb.representable
  let p := hr.snd (a ≫ i)
  let q := hr.fst' (a ≫ i)
  have hp : Etale p.left := hb.projection _ _ _ (hr.isPullback (a ≫ i))
  have hp' : Surjective p.left := ht.projection _ _ _ (hr.isPullback (a ≫ i))
  obtain ⟨W, j, hW, he, he'⟩ := SpaceFilteredPoints.exists_affine_refinement p.left
  let Z : Over B := Over.mk (j ≫ (hr.pullback (a ≫ i)).hom)
  let l : Z ⟶ hr.pullback (a ≫ i) := Over.homMk j
  let v := l ≫ q
  let c := (schemeYoneda B).map (l ≫ p) ≫ a
  have hc : IsEtale c := (isEtale_map (l ≫ p) he).comp ha
  have hc' : IsSurjective c := hs.map_comp (l ≫ p) he'
  have hw : (schemeYoneda B).map v ≫ b = c ≫ i := by
    simp only [v, q, c, p, Functor.map_comp, Category.assoc, (hr.isPullback' (a ≫ i)).w]
  have : CompactSpace Z.left := inferInstanceAs (CompactSpace W)
  let f : (I ⟶ V) → G.obj (op I) := fun t => b.app _ ⟨t⟩
  apply (Set.finite_range_iff hi).mp
  apply ((finite_image v).image f).subset
  rintro _ ⟨x, rfl⟩
  obtain ⟨t, ht'⟩ := exists_lift_atlas_algClosed c hc hc' K (𝟙 B)
    (uliftYonedaEquiv.{u+1}.symm x)
  refine ⟨t ≫ v, ⟨t, rfl⟩, ?_⟩
  have heq : (schemeYoneda B).map (t ≫ v) ≫ b = uliftYonedaEquiv.{u+1}.symm x ≫ i := by
    rw [Functor.map_comp, Category.assoc, hw, ← Category.assoc, ht']
  simpa [f] using congrArg (fun z : (schemeYoneda B).obj I ⟶ G => z.app (op I) ⟨𝟙 I⟩) heq

section Composition

open Langlands.CategoryTheory Langlands.CategoryTheory.PseudofunctorPointFiber
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

variable {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
  [∀ A : Over S, IsGroupoid (F.obj (.mk (op A)))] {U T : Over S}
  {ξ : F.obj (.mk (op U))} {x y : F.obj (.mk (op T))}

private def compose {Z : Over T} (a : PseudofunctorPointFiber.Points F ξ x Z)
    (h : (F.presheafHom x y).obj (op Z)) : PseudofunctorPointFiber.Points F ξ y Z :=
  ⟨a.1, a.2 ≪≫ asIso h⟩

private lemma compose_injective {Z : Over T} (a : PseudofunctorPointFiber.Points F ξ x Z) :
    Function.Injective (compose (y := y) a) := by
  intro h h' e
  have eq : a.2 ≪≫ asIso h = a.2 ≪≫ asIso h' := by
    simpa only [compose, Sigma.mk.injEq, heq_eq_eq, true_and] using e
  exact (cancel_epi a.2.hom).mp (congrArg Iso.hom eq)

private lemma compose_restrict {Z Z' : Over T} (q : Z' ⟶ Z)
    (a : PseudofunctorPointFiber.Points F ξ x Z) (h : (F.presheafHom x y).obj (op Z)) :
    compose (restrict F ξ x q a) ((F.presheafHom x y).map q.op h) =
      restrict F ξ y q (compose a h) := by
  dsimp only [compose, restrict]
  congr 1
  apply Iso.ext
  simp [pullIso_hom, pullHom, ← Cat.Hom₂.comp_app_assoc]

/-- Compose a variable arrow with a fixed lift of its source. -/
private def embedFiber (a : PointFiberPoints F ξ x (Over.mk (𝟙 T.left))) :
    diagonalFiber F x y ⟶ pointFiberPresheaf F ξ y where
  app Z := ↾fun h => compose (y := y) (Z := T.iteratedSliceBackward.obj Z.unop)
    ((pointFiberPresheaf F ξ x).map (Over.mkIdTerminal.from Z.unop).op a) h
  naturality {Z Z'} q := by
    apply ConcreteCategory.hom_ext
    intro h
    let r := T.iteratedSliceBackward.map q.unop
    let p := (pointFiberPresheaf F ξ x).map (Over.mkIdTerminal.from Z.unop).op a
    have hp : (pointFiberPresheaf F ξ x).map (Over.mkIdTerminal.from Z'.unop).op a =
        restrict F ξ x r p := by
      change _ = (pointFiberPresheaf F ξ x).map q
        ((pointFiberPresheaf F ξ x).map (Over.mkIdTerminal.from Z.unop).op a)
      rw [Over.mkIdTerminal.hom_ext (Over.mkIdTerminal.from Z'.unop)
        (q.unop ≫ Over.mkIdTerminal.from Z.unop), op_comp, Functor.map_comp_apply]
      rfl
    change compose (y := y) (Z := T.iteratedSliceBackward.obj Z'.unop)
      ((pointFiberPresheaf F ξ x).map (Over.mkIdTerminal.from Z'.unop).op a)
      ((F.presheafHom x y).map r.op h) = restrict F ξ y r (compose (y := y) p h)
    rw [hp]
    exact compose_restrict r p h

private lemma embedFiber_injective (a : PointFiberPoints F ξ x (Over.mk (𝟙 T.left)))
    (Z : Over T.left) : Function.Injective ((embedFiber (y := y) a).app (op Z)) :=
  compose_injective (y := y) (Z := T.iteratedSliceBackward.obj Z)
    ((pointFiberPresheaf F ξ x).map (Over.mkIdTerminal.from Z).op a)

private def arrowEquiv (x y : F.obj (.mk (op T))) :
    (x ⟶ y) ≃ (diagonalFiber F x y).obj (op (Over.mk (𝟙 T.left))) :=
  (F.presheafHomObjHomEquiv (M := x) (N := y)).trans
    ((F.presheafHom x y).mapIso (T.iteratedSliceEquiv.unitIso.app (Over.mk (𝟙 T))).symm.op).toEquiv

end Composition

private lemma exists_lift {S : Scheme.{u}} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    {U : Over S} {ξ : F.obj (.mk (op U))} (hξ : IsPresentation F (@Etale) ξ)
    {s : B ⟶ S} (x : F.obj (.mk (op (Over.mk s)))) :
    Nonempty (PointFiberPoints F ξ x I) := by
  obtain ⟨X, ⟨e⟩, V, b, _, _, he, hs⟩ := hξ (Over.mk s) x
  have : Etale V.hom := he
  obtain ⟨z, _⟩ := hs.surj (IsLocalRing.closedPoint K)
  obtain ⟨t, _⟩ := ClosedRationalPoints.exists_rationalPoint_mem (X := V) ⊤ ⟨z, trivial⟩
  exact ⟨(b ≫ e.hom).app (op I) ⟨t⟩⟩

end GeometricInertia

open GeometricInertia

/-- A quasi-compact diagonal bounds the geometric arrow sets of a Deligne–Mumford stack. -/
theorem geometricInertia : GeometricInertiaStatement.{u} := by
  intro S F hF hq K _ _ s x y
  let := hF.groupoids
  obtain ⟨U, ξ, hξ⟩ := hF.atlas
  obtain ⟨p⟩ := exists_lift hξ x
  obtain ⟨A, ⟨d⟩, hA⟩ := hq (Over.mk s) x y
  obtain ⟨W, a, ha, hs, hc⟩ := compact_atlas (S := Spec (.of K)) hA
  obtain ⟨X, ⟨e⟩, V, b, hb, ht, he, _⟩ := hξ (Over.mk s) y
  have : Etale V.hom := he
  apply (arrowEquiv x y).finite_iff.mpr
  exact finite_sections (a ≫ d.hom) (ha.comp_iso d) (hs.comp_iso d)
    (b ≫ e.hom) (hb.comp_iso e) (ht.comp_iso e) (embedFiber (y := y) p)
    (embedFiber_injective p _)

end Langlands.AlgebraicGeometry.Stacks
