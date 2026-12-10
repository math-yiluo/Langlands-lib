# Local comparisons for the cohomological transfer

The Lefschetz premise pairs geometric Frobenius at the place of the generic
Harris tower selected by \(\theta\) with the count test for
\(\theta\circ\mathrm{conj}\). This pairing comes from CM conjugation in the
normalized reflex scalar map.
[Regular Lefschetz trace and the conjugate place](HarrisTaylorCMKottwitzRegularLefschetz.md)

The lemma `finitePlaceEquiv_harrisPlace_conjugatedBase` identifies the two
places by the place equivalence of the CM automorphism.
`hasEulerPolynomialAt_pullback_cmConjugation` uses the corresponding
isomorphism of completions and preservation of residue cardinality to
transport unramifiedness and the Euler identity from the generic tower to
the count place.

The prime lemmas use the range of the places induced by embeddings into
the algebraic closure of the local field and the finiteness of the set
of places above a rational prime. The derived category construction
uses the small morphism model for a Grothendieck abelian category and
places its morphisms in the universe specified by the trace hypotheses.
