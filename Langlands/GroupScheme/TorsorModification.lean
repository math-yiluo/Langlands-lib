import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Langlands.GroupScheme.TrivialTorsor

/-!
# Torsor modification by an overlap section

The gluing step for the cocharacter maps of Ngô §§4.10.3 and 5.5.1.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Langlands.GroupScheme.FppfTorsor

/-- A torsor trivialized on two pieces with a prescribed change of frame.
The action is on the left, and the frame on `D` is the translate of
the frame on `U`. -/
def IsModification {S : Scheme.{u}} {G : GroupScheme S} {U D K : Over S}
    (i : K ⟶ U) (j : K ⟶ D) (g : K ⟶ G.X) (P : FppfTorsor G) : Prop :=
  ∃ (s : U ⟶ P.X) (t : D ⟶ P.X), j ≫ t = g • (i ≫ s)

/-- Modification on a Nisnevich square for a flat, locally finitely
presented group open in an affine group. Frames determine the
isomorphism, and arbitrary base changes preserve the modification. -/
def TorsorModificationStatement : Prop :=
  ∀ (S : Scheme.{u}) (G H : GroupScheme S) (incl : G ⟶ H)
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsOpenImmersion incl.hom.hom.left] [IsAffineHom H.X.hom]
    (U D K : Over S) (i : K ⟶ U) (j : K ⟶ D) [IsOpenImmersion U.hom] [Etale D.hom],
    IsPullback i.left j.left U.hom D.hom →
    IsIso (Limits.pullback.snd D.hom
      (Scheme.IdealSheafData.vanishingIdeal U.hom.opensRange.compl).subschemeι) →
    ∀ g : K ⟶ G.X,
      (∃ P : FppfTorsor G, IsModification i j g P) ∧
      (∀ (P Q : FppfTorsor G) (s : U ⟶ P.X) (t : D ⟶ P.X) (s' : U ⟶ Q.X) (t' : D ⟶ Q.X),
        j ≫ t = g • (i ≫ s) → j ≫ t' = g • (i ≫ s') →
        ∃! e : Hom P Q, s ≫ e.iso.hom = s' ∧ t ≫ e.iso.hom = t') ∧
      ∀ P : FppfTorsor G, IsModification i j g P →
        (∀ h : D ⟶ G.X, IsModification i j ((j ≫ h) * g) P) ∧
        ∀ (T : Scheme.{u}) (b : T ⟶ S),
          IsModification ((Over.pullback b).map i) ((Over.pullback b).map j)
            ((Over.pullback b).map g) (P.pullback b)

end Langlands.GroupScheme.FppfTorsor
