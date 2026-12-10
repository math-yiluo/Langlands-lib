import Langlands.Representation.RealReductive.UnitaryEulerPoincare.Assembly
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.Sign
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.UnitaryClassCount
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.TwistedClassCount
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.Integrability

/-!
# Proof of the association of Euler–Poincaré and twisted Lefschetz functions

`UnitaryEulerPoincareAssociationStatement n` holds for every `n`. See the paired Markdown page.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean Langlands.TraceFormula
  MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

universe w

/-- **Association of Euler–Poincaré functions of `U(p, q)` and twisted Lefschetz functions of
`GL_n(ℂ)`** (Clozel 1991, pp. 124–125). -/
theorem unitaryEulerPoincareAssociation (n : ℕ) :
    UnitaryEulerPoincareAssociationStatement.{w} n := by
  intro p hp σ hσ κ W _ _ ξK ξ hW hirr hhw hdiff F hF ξF hirrF hhwF hdiffF θF hθF hθF2
  have := hW
  have := hF
  obtain ⟨ε, hε, hsign⟩ := UnitaryEulerPoincare.sign_exists σ hσ κ W ξK ξ hirr hhw hdiff F ξF
    hirrF hhwF hdiffF θF hθF hθF2
  refine ⟨ε, hε, hsign, ?_⟩
  intro μG μU _ _ φEP fEP hφc hφs hfc hfs hL2 hL3 hE2 hE3
  exact UnitaryEulerPoincare.assembly p hp σ μG μU
    (fun _ _ h => UnitaryEulerPoincare.isRegular_iff_and_isElliptic_iff_of_isConj h)
    (fun _ hr he => UnitaryEulerPoincare.exists_isConj_unitary σ hσ hr he)
    (fun _ hr he => UnitaryEulerPoincare.exists_isConj_twistedNorm σ hσ hr he)
    (fun γ hr he _ O => by
      have := O.haar
      exact UnitaryEulerPoincare.unitary_centralizer_mass σ hσ γ hr he O.centralizer O.density)
    (fun δ hr he _ O => by
      have := O.haar
      exact UnitaryEulerPoincare.twisted_centralizer_mass σ hσ δ hr he O.centralizer O.density)
    (fun γ hr he c M => UnitaryEulerPoincare.unitary_class_count hp σ hσ μU γ hr he c M)
    (fun δ hr he c M => UnitaryEulerPoincare.twisted_class_count σ hσ μG δ hr he c M)
    (fun h hc hs γ hr _ O => by
      have := O.haar
      have := O.rightInvariant
      have := O.compatible.regular.toIsFiniteMeasureOnCompacts
      exact UnitaryEulerPoincare.integrable_unitaryOrbitFunction σ h hc hs γ hr O.quotient)
    (fun h hc hs δ hr _ O => by
      have := O.haar
      have := O.rightInvariant
      have := O.compatible.regular.toIsFiniteMeasureOnCompacts
      exact UnitaryEulerPoincare.integrable_twistedOrbitFunction σ h hc hs δ hr O.quotient)
    _ _ ε hε hsign φEP fEP hφc hφs hfc hfs hL2 hL3 hE2 hE3

end Langlands.RealReductive
