import Langlands.Correspondence.Laumon.CanonicalExtension

/-!
# The retraction theorem from Katz's special-cover equivalence

Katz (1986) derives the retraction theorem, Corollaries (1.4.10) and (1.4.11), pp. 82–83, from
his Main Theorem (1.4.1), p. 76, through Corollaries (1.4.7) and (1.4.9), pp. 81–82: the
equivalence of special coverings with coverings of the punctured neighbourhood of the end
identifies the quotient of `π₁(𝔾_m)` classifying special coverings with the Galois group of the
local field. This module states that implication between the forms of the two results in
`Langlands.Correspondence.Laumon.SpecialCovers` and
`Langlands.Correspondence.Laumon.CanonicalExtension`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **The retraction theorem from Katz's special-cover equivalence** (Katz 1986, Corollaries
(1.4.7)–(1.4.11), pp. 81–83; Laumon 1987, Théorème (2.2.2.2), p. 157):
`SpecialCoverEquivalenceStatement` implies `KatzGabberRetractionStatement`, in the same
universe `u`. -/
def KatzGabberRetractionReductionStatement : Prop :=
  SpecialCoverEquivalenceStatement.{u} → KatzGabberRetractionStatement.{u}

end Langlands.Henniart.Laumon
