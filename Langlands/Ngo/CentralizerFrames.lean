import Langlands.Ngo.TwistedCharacteristic

/-! # Split coordinates for adjoint stabilizers on twisted groups -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {τ : D →* Aut G}
  (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp τ))
  (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange f).obj G))
  (U : RelativeVector B.bundle) {T R : Over S}

namespace TwistedGroup

/-- The group coordinates paired with `splitLieFrame`. -/
def splitGroupFrame (s : ρ.F.obj (op T)) :
    ((Over.map f).obj T ⟶ G.X) ≃* (T ⟶ B.bundle.X) :=
  (baseChangePointsEquiv f G T).symm.trans (B.chart s)

omit [IsAffineHom G.X.hom] in
theorem splitGroupFrame_natural (i : R ⟶ T) (s : ρ.F.obj (op T))
    (g : (Over.map f).obj T ⟶ G.X) :
    B.splitGroupFrame (ρ.F.map i.op s) ((Over.map f).map i ≫ g) =
      i ≫ B.splitGroupFrame s g := by
  change B.chart _ ((Over.mapPullbackAdj f).homEquiv R _ _) = _
  rw [Adjunction.homEquiv_naturality_left, B.naturality]
  rfl

omit [IsAffineHom G.X.hom] in
theorem splitGroupFrame_change (s : ρ.F.obj (op T)) (d : D)
    (g : (Over.map f).obj T ⟶ G.X) :
    B.splitGroupFrame (ρ.act s (LocallyConstant.const T.left d)) g =
      B.splitGroupFrame s (g ≫ (τ d).asIso.hom.hom.hom) := by
  change B.chart _ ((Over.mapPullbackAdj f).homEquiv T _ g) =
    B.chart s ((Over.mapPullbackAdj f).homEquiv T _ _)
  rw [B.changeFrame, Adjunction.homEquiv_naturality_right]
  rfl

theorem splitLieFrame_natural (i : R ⟶ T) (s : ρ.F.obj (op T))
    (x : (Over.map f).obj T ⟶ vectorScheme G) :
    B.splitLieFrame V W U (ρ.F.map i.op s) ((Over.map f).map i ≫ x) =
      i ≫ B.splitLieFrame V W U s x := by
  change B.lieChart W U _ (𝟙 _ ≫ (Over.mapPullbackAdj f).homEquiv R _ _ ≫ _) =
    i ≫ B.lieChart W U s (𝟙 _ ≫ (Over.mapPullbackAdj f).homEquiv T _ _ ≫ _)
  rw [Category.id_comp, Category.id_comp, Adjunction.homEquiv_naturality_left,
    Category.assoc, B.lieChart_natural]

theorem splitLieFrame_change (s : ρ.F.obj (op T)) (d : D)
    (x : (Over.map f).obj T ⟶ vectorScheme G) :
    B.splitLieFrame V W U (ρ.act s (LocallyConstant.const T.left d)) x =
      B.splitLieFrame V W U s (x ≫ vectorMap (τ d).asIso.hom) := by
  let E := (Over.mapPullbackAdj f).homEquiv T (vectorScheme G)
  let j := splitLieChart V f W
  change (B.lieTwist W U).chart _ (𝟙 _ ≫ E x ≫ j.inv) =
    (B.lieTwist W U).chart s (𝟙 _ ≫ E (x ≫ _) ≫ j.inv)
  rw [Category.id_comp, Category.id_comp, TwistedSpace.changeFrame]
  apply congrArg ((B.lieTwist W U).chart s)
  apply (cancel_mono j.hom).mp
  change (E x ≫ j.inv) ≫ (lieIso W ((GroupScheme.baseChange f).mapAut G (τ d))).hom ≫
    j.hom = _ ≫ j.hom
  dsimp only [j, E]
  rw [splitLieChart_natural, ← Category.assoc, Category.assoc _ (splitLieChart V f W).inv,
    Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Adjunction.homEquiv_naturality_right]

theorem splitLieFrame_adjoint (s : ρ.F.obj (op T)) (g : (Over.map f).obj T ⟶ G.X)
    (x : (Over.map f).obj T ⟶ vectorScheme G) :
    B.splitLieFrame V W U s ((adjointAction G).act g x) =
      U.adjointAction.act (B.splitGroupFrame s g) (B.splitLieFrame V W U s x) := by
  let E := (Over.mapPullbackAdj f).homEquiv T (vectorScheme G)
  let j := splitLieChart V f W
  let h := (baseChangePointsEquiv f G T).symm g
  change B.lieChart W U s (𝟙 _ ≫ E _ ≫ j.inv) =
    U.adjointAction.act (B.chart s h) (B.lieChart W U s (𝟙 _ ≫ E x ≫ j.inv))
  rw [Category.id_comp, Category.id_comp, ← B.lieChart_adjoint]
  apply congrArg (B.lieChart W U s)
  apply (cancel_mono j.hom).mp
  apply E.symm.injective
  dsimp only [j, E, h]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.symm_apply_apply,
    splitLieChart_adjoint, MulEquiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Equiv.symm_apply_apply]

end TwistedGroup

namespace ToralTwist.KostantPair

variable {B V W U} {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)

theorem retraction_frame (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ vectorScheme G) :
    B.splitLieFrame V W U s x ≫ K.pair.characteristic ≫ K.pair.sectionMap =
      B.splitLieFrame V W U s (x ≫ χ ≫ ε) := by
  rw [← Category.assoc, K.characteristic_frame, K.section_frame, Category.assoc]

theorem fixed_frame_iff (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ vectorScheme G)
    (g : (Over.map f).obj T ⟶ G.X) :
    U.adjointAction.act (B.splitGroupFrame s g)
      (B.splitLieFrame V W U s x ≫ K.pair.characteristic ≫ K.pair.sectionMap) =
        B.splitLieFrame V W U s x ≫ K.pair.characteristic ≫ K.pair.sectionMap ↔
    (adjointAction G).act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε := by
  rw [K.retraction_frame, ← B.splitLieFrame_adjoint, Equiv.apply_eq_iff_eq]

end ToralTwist.KostantPair
end Langlands.Ngo
