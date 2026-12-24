import Langlands.Ngo.Endoscopy.Pinned

/-! # Comparing pinned complex dual groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo

/-- The Chevalley pinning on the complex dual group. -/
abbrev complexPin (D : BasedDatum.{0,0,0}) := splitPinning (dualDatum D) ℂ

/-- An actual pinned comparison of complex duals. -/
abbrev DualIso (D E : BasedDatum.{0,0,0}) := SplitPinning.Iso (complexPin D) (complexPin E)

/-- The pullback of characters of the dual torus is the coweight map.
The roots are relabelled by the given index equivalence. -/
def ComparesDual (D E : BasedDatum.{0,0,0}) (e : RootPairing.Equiv D.datum E.datum)
    (f : DualIso D E) : Prop :=
  (∀ y : E.Y, f.torusIso.hom ≫ charOf ℂ y = charOf ℂ (e.coweightMap y)) ∧
    f.indexEquiv = e.indexEquiv

/-- Functorial pinned lifts of based identifications, including their effect
on the complex torus and compatibility with the pinned outer action. -/
def DualComparisonStatement : Prop :=
  ∀ (D E : BasedDatum.{0,0,0}) (e : RootPairing.Equiv D.datum E.datum),
    ((∀ a, a ∈ D.base.support ↔ e.indexEquiv a ∈ E.base.support) →
      ∃! f : DualIso D E, ComparesDual D E e f) ∧
    ComparesDual D D (RootPairing.Equiv.id D.datum) (SplitPinning.Iso.refl _) ∧
    ∀ f : DualIso D E, ComparesDual D E e f →
      (∀ (J : BasedDatum.{0,0,0}) (u : RootPairing.Equiv E.datum J.datum) (g : DualIso E J),
        ComparesDual E J u g → ComparesDual D J (u.comp e) (f.trans g)) ∧
      (∀ κ : DualTorus D, dualSection D κ ≫ f.groupIso.hom.hom.hom =
        dualSection E (κ.comp e.coweightMap.toAddMonoidHom.toMultiplicative)) ∧
      ∀ (a : basedAutomorphisms D.datum D.base) (b : basedAutomorphisms E.datum E.base),
        e.comp a.val = b.val.comp e →
        (dualPinnedAction D a).asIso ≪≫ f.groupIso = f.groupIso ≪≫ (dualPinnedAction E b).asIso

end Langlands.Endoscopy.MW
