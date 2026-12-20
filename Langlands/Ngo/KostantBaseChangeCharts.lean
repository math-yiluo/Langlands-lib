import Langlands.Ngo.TwistedCentralizerBaseChange
import Langlands.Ngo.EtaleCoordinateChange

/-! # Pullback isomorphisms in the three systems of split coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

section Over

variable {S S' F : Scheme.{u}} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {f : S ⟶ F} {X : Over F} {a : D → (X ⟶ X)}
  {Y : Over S} {Z T R : Over S'} (j : S' ⟶ S)

theorem overPoints_apply (e : (Over.pullback j).obj Y ≅ Z) (x : (Over.map j).obj T ⟶ Y) :
    overPoints j e x = ((Over.mapPullbackAdj j).homEquiv T Y) x ≫ e.hom := by
  change 𝟙 T ≫ ((Over.mapPullbackAdj j).homEquiv T Y) x ≫ e.hom = _
  rw [Category.id_comp]

theorem overPoints_natural (e : (Over.pullback j).obj Y ≅ Z)
    (i : R ⟶ T) (x : (Over.map j).obj T ⟶ Y) :
    i ≫ overPoints j e x = overPoints j e ((Over.map j).map i ≫ x) := by
  rw [overPoints_apply, overPoints_apply, Adjunction.homEquiv_naturality_left, Category.assoc]

theorem EtaleCoordinates.baseChange_iso (C : EtaleCoordinates ρ f a Y)
    (E : EtaleCoordinates (ρ.pullback j) (j ≫ f) a Z) :
    ∃! e : (Over.pullback j).obj Y ≅ Z, ∀ {T : Over S'} (s : (ρ.pullback j).F.obj (op T))
      (x : (Over.map f).obj ((Over.map j).obj T) ⟶ X),
      overPoints j e (C.eval (T := (Over.map j).obj T) s x) =
        E.eval s ((Over.mapComp j f).hom.app T ≫ x) := by
  obtain ⟨e, he, _⟩ := (C.pullback j).existsUnique_iso E
  have he' {T : Over S'} (s : (ρ.pullback j).F.obj (op T))
      (x : (Over.map f).obj ((Over.map j).obj T) ⟶ X) :
      overPoints j e (C.eval (T := (Over.map j).obj T) s x) =
        E.eval s ((Over.mapComp j f).hom.app T ≫ x) := by
    have h := he s ((Over.mapComp j f).hom.app T ≫ x)
    change ((Over.mapPullbackAdj j).homEquiv T Y)
        (C.eval (T := (Over.map j).obj T) s
          ((Over.mapComp j f).inv.app T ≫ ((Over.mapComp j f).hom.app T ≫ x) ≫ 𝟙 X)) ≫ e.hom = _ at h
    rw [Category.comp_id, Iso.inv_hom_id_app_assoc] at h
    rw [overPoints_apply]
    exact h
  refine ⟨e, he', ?_⟩
  intro b hb
  apply Iso.ext
  apply (ρ.pullback j).hom_ext
  intro T y s
  obtain ⟨z, rfl⟩ := ((Over.mapPullbackAdj j).homEquiv T Y).surjective y
  obtain ⟨x, rfl⟩ := (C.eval (T := (Over.map j).obj T) s).surjective z
  rw [← overPoints_apply, ← overPoints_apply, hb, he']

end Over

section Coordinates

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {τ : D →* Aut G}
  (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp τ))
  (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange f).obj G))
  (U : RelativeVector B.bundle)

omit [IsAffineHom G.X.hom] in
def TwistedGroup.groupCoordinates :
    EtaleCoordinates ρ f (fun d => (τ d).asIso.hom.hom.hom) B.bundle.X where
  eval s := (B.splitGroupFrame s).toEquiv
  natural := B.splitGroupFrame_natural
  change := B.splitGroupFrame_change

def TwistedGroup.lieCoordinates :
    EtaleCoordinates ρ f (fun d => vectorMap (τ d).asIso.hom) U.X where
  eval := B.splitLieFrame V W U
  natural := B.splitLieFrame_natural V W U
  change := B.splitLieFrame_change V W U

variable (p : SplitPinning G)
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} (e : RootPairing.Equiv p.rootDatum P)
  {a : D →* P.Aut} (A : ToralTwist f ρ a)

def ToralTwist.baseCoordinates : EtaleCoordinates ρ f
    (fun d => (toralBaseIso k e).inv ≫ (toralBaseTransport k P (a d)).asIso.hom ≫
      (toralBaseIso k e).hom) A.base.bundle where
  eval := A.splitBaseFrame p e
  natural {T R} i s x := by
    change A.base.chart _ ((Over.mapPullbackAdj f).homEquiv R _
      (𝟙 _ ≫ ((Over.map f).map i ≫ x) ≫ (toralBaseIso k e).inv)) =
        i ≫ A.base.chart s ((Over.mapPullbackAdj f).homEquiv T _
          (𝟙 _ ≫ x ≫ (toralBaseIso k e).inv))
    rw [Category.id_comp, Category.id_comp, Category.assoc, Adjunction.homEquiv_naturality_left,
      A.base.naturality]
  change {T} s d x := by
    change A.base.chart _ ((Over.mapPullbackAdj f).homEquiv T _
      (𝟙 _ ≫ x ≫ (toralBaseIso k e).inv)) =
        A.base.chart s ((Over.mapPullbackAdj f).homEquiv T _
          (𝟙 _ ≫ (x ≫ (toralBaseIso k e).inv ≫ (toralBaseTransport k P (a d)).asIso.hom ≫
            (toralBaseIso k e).hom) ≫ (toralBaseIso k e).inv))
    rw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← Category.assoc, A.base.changeFrame,
      Adjunction.homEquiv_naturality_right _ _ (toralBaseTransport k P (a d)).asIso.hom]
    rfl

end Coordinates

namespace ToralTwist.KostantPair

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  {S' : Scheme.{u}} (j : S' ⟶ S)
  {A' : ToralTwist (j ≫ f) (ρ.pullback j) a}
  {B' : TwistedGroup (ρ.pullback j) (((GroupScheme.baseChange (j ≫ f)).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {W' : RelativeVector ((GroupScheme.baseChange (j ≫ f)).obj G)}
  {U' : RelativeVector B'.bundle} (K' : KostantPair p e A' B' V W' U' χ ε)

theorem existsUnique_charts : ∃! _L : BaseChangeCharts j K K', True := by
  obtain ⟨g, hg, ug⟩ := EtaleCoordinates.baseChange_iso j B.groupCoordinates B'.groupCoordinates
  obtain ⟨x, hx, ux⟩ := EtaleCoordinates.baseChange_iso j
    (B.lieCoordinates V W U) (B'.lieCoordinates V W' U')
  obtain ⟨c, hc, uc⟩ := EtaleCoordinates.baseChange_iso j
    (A.baseCoordinates p e) (A'.baseCoordinates p e)
  refine ⟨⟨g,x,c,hg,hx,hc⟩, trivial, ?_⟩
  rintro ⟨g',x',c',hg',hx',hc'⟩ -
  obtain rfl := ug g' hg'
  obtain rfl := ux x' hx'
  obtain rfl := uc c' hc'
  rfl

end ToralTwist.KostantPair
end Langlands.Ngo
