import Langlands.Ngo.Hitchin.SpringerDiscFrame
import Langlands.Ngo.Hitchin.PicardFrameTransport

/-! # Framed global torsors classified by a product of disc Grassmannians -/

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

section
variable {S : Scheme.{u}} {G : GroupScheme S} {I : FppfTorsor G}
  (U : Over S) [Flat ((baseChange U.hom).obj G).X.hom]
  [LocallyOfFinitePresentation ((baseChange U.hom).obj G).X.hom]
  (t : Over.mk (𝟙 U.left) ⟶ (I.pullback U.hom).X)

/-- Present an open framing as a comparison from a fixed trivialized bundle. -/
def frameArrow : FramedTorsor G U ⥤
    StructuredArrow (I.pullback U.hom) (pullbackFunctor G U.hom) where
  obj P := StructuredArrow.mk (Y := P.torsor) (openFrameEquiv (I := I) U t P.torsor P.frame)
  map {P Q} f := StructuredArrow.homMk f.torsorMap
    ((openFrameEquiv_map (I := I) U t P.torsor Q.torsor P.frame f.torsorMap).trans
      (congrArg (openFrameEquiv (I := I) U t Q.torsor) f.comm))
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

/-- An isomorphism respecting the comparison is exactly a framed isomorphism. -/
def frameArrowEquivalence : FramedTorsor G U ≌
    StructuredArrow (I.pullback U.hom) (pullbackFunctor G U.hom) := by
  let F := frameArrow (I := I) U t
  have : F.Full := ⟨by
    intro P Q a
    refine ⟨⟨a.right, ?_⟩, StructuredArrow.hom_ext _ _ rfl⟩
    apply (openFrameEquiv (I := I) U t Q.torsor).injective
    exact (openFrameEquiv_map (I := I) U t P.torsor Q.torsor P.frame a.right).symm.trans
      (StructuredArrow.w a)⟩
  have : F.Faithful := ⟨fun {_ _} {_ _} h =>
    FramedTorsor.Hom.ext (congrArg (fun a => a.right) h)⟩
  have : F.EssSurj := ⟨by
    intro M
    let e := openFrameEquiv (I := I) U t M.right
    refine ⟨⟨M.right, e.symm M.hom⟩, ⟨StructuredArrow.isoMk (Iso.refl _) ?_⟩⟩
    rw [Iso.refl_hom, (pullbackFunctor G U.hom).map_id, Category.comp_id]
    exact e.apply_symm_apply M.hom⟩
  have : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact F.asEquivalence

end

private def classifyPatches {ι₀ : Type u} {C : Type w} [Category.{v} C] [IsGroupoid C]
    {V W : ι₀ → Type w} [∀ i, Category.{v} (V i)] [∀ i, Category.{v} (W i)]
    {L : ∀ i, C ⥤ W i} {D : ∀ i, V i ⥤ W i} {A : C}
    {T : Type w} [Groupoid.{v} T] (e : T ≌ DiscFrames.Patches L D)
    {I : Type z} (m : DiscFrames.Modifications L D A ≌ Discrete I) :
    StructuredArrow A (e.functor ⋙ DiscFrames.away L D) ≌ Discrete I :=
  (DiscFrames.frameClassifier e m).asEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) (R : CommAlgCat.{u} k)
  (s : Finset X.left) (δ : ∀ x : s, Coordinate X x)

/-- Coordinates identifying the individual disc and puncture of the patching
diagram with the ordinary power series disc and its puncture over `R`. -/
structure DiscCoordinates where
  u (x : s) : (discSpec (k := CommRingCat.of k) R).left ⟶ curve X R
  disc (x : s) : Over.mk (u x) ≅ discAt X R s δ x
  punctured (x : s) : Over.mk ((puncture (k := CommRingCat.of k) R).left ≫ u x) ≅
    punctureAt X R s δ x
  comm (x : s) : (punctured x).hom ≫ punctureIn X R s δ x =
    DiscLoop.inclusion (k := CommRingCat.of k) R (u x) ≫ (disc x).hom

namespace DiscCoordinates
variable {X R s δ} (c : DiscCoordinates X R s δ)
  [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))
  {G : GroupScheme (curve X R)}
  {H : s → GroupScheme (Spec (.of (PowerSeries k)))}
  (e : ∀ x : s, (baseChange (c.u x)).obj G ≅ discGroup (k := CommRingCat.of k) (H x) R)

local notation "U" => FamilyDisc.away X R s hs
local notation "i₀" => punctureOpen X R s δ hs
local notation "j₀" => punctureIn X R s δ
local notation "Point" => Grassmannian (k := CommRingCat.of k)

/-- The map to the complement in the given puncture coordinates. -/
def intoOpen (x : s) : Over.mk ((puncture (k := CommRingCat.of k) R).left ≫ c.u x) ⟶ U :=
  (c.punctured x).hom ≫ i₀ x

/-- Read all local classes directly from the global bundle and its open section. -/
def classes (P : FramedTorsor G U) : ∀ x : s, Point (H x) R := fun x =>
  Quotient.mk _ (DiscLoop.framed (e x) (P.torsor.pullback (c.u x))
    (discFramePoint P.torsor (DiscLoop.inclusion (k := CommRingCat.of k) R (c.u x))
      (c.intoOpen hs x ≫ P.frame)))

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  [∀ x, IsAffineHom (H x).X.hom]

local instance : Flat ((baseChange (U).hom).obj G).X.hom :=
  inferInstanceAs (Flat (Limits.pullback.snd G.X.hom (U).hom))
local instance : LocallyOfFinitePresentation ((baseChange (U).hom).obj G).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Limits.pullback.snd G.X.hom (U).hom))

local notation "I₀" => FppfTorsor.trivial G
local notation "t₀" => (1 : Over.mk (𝟙 (Over.left U)) ⟶
  Grp.X (Functor.obj (baseChange (Over.hom U)) G))
local notation "L" => fun x : s => reindex G (i₀ x)
local notation "D" => fun x : s => reindex G (j₀ x)
local notation "E" => indexedTorsorGluing X R s δ hs G cartierDiagramStatement

/-- Apply the Grassmannian equivalence independently on each patch. -/
def factors :
    DiscFrames.Modifications L D ((I₀).pullback (U).hom) ≌ Discrete (∀ x : s, Point (H x) R) :=
  discreteProduct fun x : s => modificationClasses (i₀ x) (j₀ x) (e x)
    (c.disc x) (c.punctured x) (c.comm x) (I := (I₀).pullback (U).hom) (toUnit _ ≫ t₀)

/-- Patching and the individual Grassmannian classifications give an equivalence. -/
def equivalence : FramedTorsor G U ≌ Discrete (∀ x : s, Point (H x) R) :=
  (frameArrowEquivalence (I := I₀) U t₀).trans
    (classifyPatches (C := FppfTorsor.Fiber G U) E (c.factors hs e))

theorem equivalence_obj (P : FramedTorsor G U) :
    ((c.equivalence hs e).functor.obj P).as = c.classes hs e P := by
  funext x
  let g := openFrameEquiv (I := I₀) U t₀ P.torsor P.frame
  let a := torsorDisc (I := (I₀).pullback (U).hom) X R s δ hs P.torsor g x
  let F := modificationClasses (i₀ x) (j₀ x) (e x)
    (c.disc x) (c.punctured x) (c.comm x) (I := (I₀).pullback (U).hom) (toUnit _ ≫ t₀)
  refine (Discrete.eq_of_hom (F.functor.map a.hom)).trans ?_
  unfold classes intoOpen
  rw [Category.assoc]
  exact modificationClasses_direct (i₀ x) (j₀ x) (e x) (c.disc x) (c.punctured x) (c.comm x)
    (B := I₀) t₀ P.torsor P.frame

theorem classes_surjective : Function.Surjective (c.classes hs e) := by
  intro z
  let F := c.equivalence hs e
  refine ⟨F.inverse.obj ⟨z⟩, ?_⟩
  rw [← equivalence_obj]
  exact Discrete.eq_of_hom (F.counitIso.app ⟨z⟩).hom

theorem classes_eq_iff (P Q : FramedTorsor G U) :
    c.classes hs e P = c.classes hs e Q ↔ Nonempty (P ⟶ Q) := by
  rw [← equivalence_obj, ← equivalence_obj]
  let F := (c.equivalence hs e).functor
  exact ⟨fun h => ⟨F.preimage (eqToHom (Discrete.ext h))⟩,
    fun ⟨a⟩ => Discrete.eq_of_hom (F.map a)⟩

end DiscCoordinates
end Langlands.Ngo.Hitchin.DiscProduct
