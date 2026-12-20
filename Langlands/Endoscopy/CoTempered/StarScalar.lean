import Langlands.Endoscopy.CoTempered.StarEquation

/-! # Extracting (⋆) from the two paths and the selected standard -/

namespace Langlands.Endoscopy.CoTempered
universe u g r i o

/-- The scalar step in AGIKMS Corollary 6.5.2. The image and top action are
those of Lemma 6.4.3. The last two hypotheses are the extension and path
identity of Theorem 6.5.1 for the same quotient and the same three maps. -/
def StarScalarStatement : Prop :=
  ∀ {D : StarData.{u,g,r,i,o}} (M : StarMaps D), M.Specialization →
    ∀ c : ℂ, LocalFactor.ExtendsAtZero D.factors.ratio c →
      (∀ v, M.paired (M.vertical v) = c • M.vertical (M.top v)) →
      (M.Acts ↔ D.Equation)

end Langlands.Endoscopy.CoTempered
