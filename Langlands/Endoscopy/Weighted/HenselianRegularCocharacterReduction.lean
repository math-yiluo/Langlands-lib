import Langlands.Endoscopy.Weighted.FixedTorusCentralizer
import Langlands.Endoscopy.Weighted.HenselianFixedCoset

/-! # The regular integral cocharacter from Steinberg's centralizer theorem

The integral cocharacter of `HenselianFixedCosetRegularCocharacterStatement` comes from a split
maximal torus of the reductive model of the fixed group, through the field statement
`FixedTorusCentralizerStatement`. This module states that implication.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted

universe u

/-- **The regular integral cocharacter from Steinberg's theorem.** Over a field of characteristic
zero, the centralizer of a maximal torus of the neutral fixed group of a finite-order automorphism
is a maximal torus (`FixedTorusCentralizerStatement`); this implies, over every strictly Henselian
Noetherian valuation ring, the existence of an integral cocharacter of the model of the fixed group
whose centralizer is the generic fibre of a closed split torus of the model of the group
(`HenselianFixedCosetRegularCocharacterStatement`). -/
def HenselianFixedCosetRegularCocharacterReductionStatement : Prop :=
  FixedTorusCentralizerStatement.{u} → HenselianFixedCosetRegularCocharacterStatement.{u}

end Langlands.Endoscopy.Weighted
