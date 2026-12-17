import Langlands.Ngo.CameralRootOpen
import Langlands.Ngo.CameralFactorization
import Langlands.GroupScheme.AffinePointComparison

/-! # The cameral comparison on group schemes and identity components -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u v z

namespace Langlands.Ngo
namespace Cameral

variable {k : Type u} [Field k] {I : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y} (M : FixedModel k P)
  {J : GroupScheme (Spec (CommRingCat.of (toralInvariants k P)))}
  (j : J.affinePointFunctor ⟶ fixed k P)

/-- The effect of the morphism of group schemes on every affine test. -/
def Represents (f : J ⟶ M.group.toGrp) : Prop :=
  ∀ (A : Test k P) (x : J.affinePoints A),
    M.pointsIso.hom.app A (J.affinePointsTarget f A x) = j.app A x

variable {M j}

theorem Represents.unique [IsAffine J.X.left] {f g : J ⟶ M.group.toGrp}
    (hf : Represents M j f) (hg : Represents M j g) : f = g := by
  apply AffinePointComparison.hom_ext J
  intro A x
  exact ((ConcreteCategory.isIso_iff_bijective (M.pointsIso.hom.app A)).mp
    (by infer_instance)).1 ((hf A x).trans (hg A x).symm)

/-- Passage from the affine comparison to the morphism of group schemes. -/
def realize (M : FixedModel k P) [IsAffine J.X.left] (j : J.affinePointFunctor ⟶ fixed k P) :
    J ⟶ M.group.toGrp := by
  have := M.affine
  exact AffinePointComparison.map (j ≫ M.pointsIso.inv)

theorem represents_realize [IsAffine J.X.left] : Represents M j (realize M j) := by
  have := M.affine
  intro A x
  rw [affinePointsTarget_apply, realize, AffinePointComparison.map_points]
  exact ConcreteCategory.congr_hom (M.pointsIso.inv_hom_id_app A) (j.app A x)

/-- If the comparison identifies the source with the root functor, it factors
as an isomorphism to any open model followed by the given inclusion. -/
theorem Represents.factor [IsAffine J.X.left] {f : J ⟶ M.group.toGrp}
    (hf : Represents M j f) (N : RootModel M)
    (e : J.affinePointFunctor ≅ rootFunctor k P) (he : e.hom ≫ inclusion k P = j) :
    ∃ d : J ≅ N.group.toGrp, d.hom ≫ N.incl = f := by
  have := N.affine
  let d := AffinePointComparison.iso (e ≪≫ N.pointsIso.symm)
  refine ⟨d, Represents.unique ?_ hf⟩
  intro A x
  change M.pointsIso.hom.app A (affinePointsTarget N.group.toGrp N.incl A
    (x ≫ d.hom.hom.hom)) = _
  rw [N.incl_app, show x ≫ d.hom.hom.hom = _ from
    AffinePointComparison.iso_hom_points (e ≪≫ N.pointsIso.symm) A x]
  have hh : N.pointsIso.hom.app A ((e ≪≫ N.pointsIso.symm).hom.app A x) = e.hom.app A x :=
    ConcreteCategory.congr_hom (N.pointsIso.inv_hom_id_app A) (e.hom.app A x)
  rw [hh, ← he]
  rfl

theorem Represents.open_of_factor [IsAffine J.X.left] {f : J ⟶ M.group.toGrp}
    (hf : Represents M j f) (N : RootModel M)
    (e : J.affinePointFunctor ≅ rootFunctor k P) (he : e.hom ≫ inclusion k P = j) :
    IsOpenImmersion f.hom.hom.left := by
  obtain ⟨d, rfl⟩ := hf.factor N e he
  have := N.immersion
  change IsOpenImmersion (d.hom.hom.hom.left ≫ N.incl.hom.hom.left)
  have : IsIso d.hom.hom.hom.left :=
    inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map d.hom))
  infer_instance

/-- Compatibility with any pair of models of the relative identity components. -/
def IdentifiesNeutral {S : Scheme.{u}} {H G : GroupScheme S} (f : H ⟶ G) : Prop :=
  ∀ (C D : GroupScheme S) (i : C ⟶ H) (l : D ⟶ G),
    IsRelativeIdentityComponent H i → IsRelativeIdentityComponent G l →
      ∃ d : C ≅ D, d.hom ≫ l = i ≫ f

theorem identifiesNeutral_of_open {S : Scheme.{u}} {H G : GroupScheme S}
    [Smooth G.X.hom] (f : H ⟶ G) [IsOpenImmersion f.hom.hom.left] : IdentifiesNeutral f := by
  intro C D i l hi hl
  have h := RelativeIdentityComponent.comp_open f i hi
  exact ⟨h.iso hl, h.iso_hom_comp hl⟩

end Cameral

/-- The normalized comparison has a unique realization on group schemes.
It is an open immersion inducing an isomorphism on relative identity components. -/
def CameralNeutralStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ M : Cameral.FixedModel k p.rootDatum,
      ∃ (j : affinePointFunctor (regularCentralizer b ε) ⟶ Cameral.fixed k p.rootDatum)
        (f : regularCentralizer b ε ⟶ M.group.toGrp),
        Cameral.IsComparison p b ε j ∧ Cameral.Represents M j f ∧
        (∀ g, Cameral.Represents M j g → g = f) ∧
        IsOpenImmersion f.hom.hom.left ∧ Cameral.IdentifiesNeutral f

end Langlands.Ngo
