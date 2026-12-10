# Proof of the reduction for normalized induction

`ParabolicPair.exists_cartan_sum` builds the ambient real Cartan by adjoining
the split part of the parabolic to the given zero-Levi Cartan. Complexification
preserves the Cartan condition. The split-Cartan input applies because the
complexified Lie algebras have central radical. Their split-Cartan structures
give the abelian and weight decomposition hypotheses for finiteness of the
absolute Weyl group of the ambient Cartan.

`harishChandraParameter_orbits` derives the unique central character at each
parameter from the Harish-Chandra isomorphism and derives the orbit criterion
from equality of invariant evaluations. On the constructed Cartan sum,
`parabolicInductionParameterReduction` gives the character of the normalized
induction with parameter \(\Lambda_\sigma+\nu\).

For a fixed inducing parameter, restricting to pairs \((a,0)\) recovers the
exponent \(a\mapsto \nu(a)\). Thus each Weyl translate permits at most one
exponent. The proof of `ParabolicPair.inductionExponent_fibre` chooses a Weyl
element for each exponent in the fibre and uses this uniqueness to show the
choice is injective, giving both finiteness and the cardinality bound.

This implements the Cartan parameter calculation and orbit criterion in Knapp,
*Representation Theory of Semisimple Groups* (1986), Propositions 8.20 and
8.22, printed pp. 224–225.
