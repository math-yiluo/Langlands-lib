import Langlands.Stabilization.Descent.NonstandardComparison

/-! # The identity case of the nonstandard unipotent comparison -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard
open scoped Local

universe u

/-- The same pin and Haar measure are used on the two sides. Identity
of the toral map suffices even with distinct representatives in a row. -/
def NonstandardIdentityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (v : Place F) (A : LocalPin v) (T : Triple A A), (∀ X, T.lieMap X = X) →
      ∀ (dg : AmbientHaar A) (e : Data T dg dg), BothWays T dg dg →
        ∀ f g, Matches T dg dg f g ↔ e.left.classOf f = e.left.classOf g) ∧
    ∀ (V : Finset (Place F)) (A : Pinned F) (P : Pins V) (U : Ordinary.{u} A V)
      (C : Chart U P) (D : Comparison P P), D.dh = D.dg →
      (∀ v X, (D.triple v).lieMap X = X) → D.LocalConditions → C.GermConditions →
      (∀ H, C.Represents D.dg H → FiniteSlices D.first H) →
      D.Correspond C C ∧ D.EqualOnMatches C C

end Langlands.Stabilization.Descent.Nonstandard
