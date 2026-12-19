import Langlands.Endoscopy.Weighted.CentralizerModel
import Langlands.Endoscopy.Weighted.IntegralFixed
import Langlands.Endoscopy.Weighted.FixedLeviCentralizer
import Langlands.Geometry.Building.ReductiveModelTorus

/-! # Reduction of the good position of the connected centralizer -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

universe u v w

/-- Good position of the connected centralizer of a prime-to-`p` point of a twisted Levi coset
(Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3, p. 142) follows from three
results: reductive models of connected fixed groups of tame automorphisms
(`IntegralFixedStatement`), the description of the connected fixed group of a stable Levi
subgroup as a split-torus centralizer (`FixedLeviCentralizerStatement`), and the existence of a
torus with maximally split generic fibre in a reductive model
(`Langlands.Geometry.Building.ReductiveModelTorusStatement`). -/
def CentralizerModelReductionStatement : Prop :=
  IntegralFixedStatement.{u} → FixedLeviCentralizerStatement.{u} →
    Langlands.Geometry.Building.ReductiveModelTorusStatement.{u} →
    CentralizerModelStatement.{u, v, w}

end Langlands.Endoscopy.Weighted
