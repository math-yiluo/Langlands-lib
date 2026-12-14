# The Frobenius field of a regular Hecke fixed tuple

For a Harris trait Hecke fixed tuple, `traitFrobeniusCenterMap` is the map on completed algebras at a retained rational prime obtained by restricting an away Weil frame. Faithfulness follows from the Tate action. For a frame in the level orbit the generator maps to the local component of the framed Frobenius, by evaluation at the unit.

Given place charts above the excluded prime and a separable polynomial of the unitary rank, `traitFrobeniusRealization` embeds the Frobenius algebra in the original central simple algebra by `PlaceTensor.realization_of_away`. The image of the generator has the prescribed reduced characteristic polynomial.

When the test has regular support and is nonzero at this framed Frobenius, `traitFrobeniusPolynomial_of_support` supplies the two polynomial hypotheses. Under the global division condition, `traitFrobeniusPolynomial_irreducible` proves irreducibility over the CM center. The definition `traitFrobeniusField` gives a field structure on the original Frobenius algebra. The embedding transports absence of zero divisors, and the algebra is finite dimensional over the center. This step gives no compatibility of the rational embedding with the PEL involution.
