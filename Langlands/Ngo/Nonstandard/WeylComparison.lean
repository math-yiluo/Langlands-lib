import Langlands.Endoscopy.Nonstandard.PairedRootData

/-! # Conjugation of Weyl actions under a rational isogeny -/

noncomputable section

open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- Two root indices whose rational lines correspond, regardless of signs. -/
def MatchesRootLine {A B : BasedDatum} (ψ : Isogeny A B) (i : A.I) (j : B.I) : Prop :=
  (ℚ ∙ ψ.pull (ratMap B.X (B.datum.root j))) = ℚ ∙ ratMap A.X (A.datum.root i)

/-- The reflection assertion underlying Ngô §1.12.4. -/
def ReflectionComparisonStatement {A B : BasedDatum} (ψ : Isogeny A B) : Prop :=
  ∀ (i : A.I) (j : B.I), MatchesRootLine ψ i j → ∀ x : B.XQ,
    (A.datum.reflection i).baseChange ℤ ℚ _ _ (ψ.pull x) =
      ψ.pull ((B.datum.reflection j).baseChange ℤ ℚ _ _ x)

/-- The rational character action determines the comparison of the Weyl groups. -/
def IntertwinesWeyl {A B : BasedDatum} (ψ : Isogeny A B)
    (e : A.datum.weylGroup ≃* B.datum.weylGroup) : Prop :=
  ∀ (w : A.datum.weylGroup) (x : B.XQ),
    w.val.weightEquiv.baseChange ℤ ℚ _ _ (ψ.pull x) =
      ψ.pull ((e w).val.weightEquiv.baseChange ℤ ℚ _ _ x)

/-- Ngô §1.12.4, with uniqueness expressed through the character action. -/
def WeylComparisonStatement {A B : BasedDatum} (ψ : Isogeny A B) : Prop :=
  ∃! e : A.datum.weylGroup ≃* B.datum.weylGroup, IntertwinesWeyl ψ e

end Langlands.Ngo.Nonstandard
