import Langlands.Ngo.Hitchin.LineArcCentre
import Langlands.Ngo.Hitchin.LineCentre

/-! # Central representatives on affine tests of a line twist -/

universe u v w

namespace Langlands.Ngo.Hitchin

set_option maxHeartbeats 900000 in
/-- One family of sections works for every test and every toral lift on that test. -/
theorem lineArcCentreProof : LineArcCentreStatement.{u,v,w} := by
  intro hc ht ha k _ G _ p χ ε L e S f D _ ρ a A β B V W U K E R F _ _ _ P s d δ M σ h
    _ _ _ hg hn b z w l hl hr
  exact lineArcCentre K s δ M h hc ht ha hg hn b z w l hl hr

end Langlands.Ngo.Hitchin
