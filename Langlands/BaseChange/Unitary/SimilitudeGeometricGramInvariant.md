# The geometric stabilizer invariant in algebra coordinates

`HasGeometricGramInvariant` records the conjugacy and centralizer equations of `IsSimilitudeStabilizerInvariant` in the algebra model for a fixed choice of centralizer lift. The two conjugators are similitudes over the extended coefficient algebra.

The Galois boundary of a centralizer lift with rational norm has norm one by naturality. Such a unit gives an ordinary centralizer point by taking multiplier one. Comparing the underlying units and multipliers therefore detects the full transported cocycle equation. `TwistedGramWitness.geometricGramInvariant_iff` replaces the chosen norm conjugator by the algebra conjugator of the witness using commutativity of the centralizer. In the converse direction norm surjectivity produces a similitude conjugator. The twisted witness comparison then identifies exactly the equations of `HasGramBoundary`.
