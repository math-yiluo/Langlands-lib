import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# An étale neighborhood retaining just the chosen lift of a closed subscheme

This is the geometric preparation for a modification at the marked
section in Ngô §5.5.1.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

/-- Remove the other lifts over a closed subscheme. The remaining étale
neighborhood induces an isomorphism over the closed subscheme and over
the reduced closed complement of its open complement. -/
def EtaleMarkedNeighborhoodStatement : Prop :=
  ∀ (S Z E : Scheme.{u}) (z : Z ⟶ S) [IsClosedImmersion z] (e : E ⟶ S) [Etale e]
    (a : Z ⟶ E), a ≫ e = z →
    ∃ (V : E.Opens) (t : Z ⟶ V),
      (∀ x : E, x ∈ V ↔ e x ∉ Set.range z ∨ x ∈ Set.range a) ∧
      t ≫ V.ι = a ∧
      Etale (V.ι ≫ e) ∧
      IsPullback t (𝟙 Z) (V.ι ≫ e) z ∧
      IsIso (Limits.pullback.snd (V.ι ≫ e) z) ∧
      ∀ (U : Scheme.{u}) (u : U ⟶ S) [IsOpenImmersion u],
        Set.range u = (Set.range z)ᶜ →
          IsIso (Limits.pullback.snd (V.ι ≫ e)
            (Scheme.IdealSheafData.vanishingIdeal u.opensRange.compl).subschemeι)

end Langlands.AlgebraicGeometry
