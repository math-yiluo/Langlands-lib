# Compact bounds on the parameters of a fixed Cartan

`Langlands.HarmonicAnalysis.UnitConjugation.exists_compact_cartanParameters`
bounds the parameters in a fixed commutative reduced subalgebra of a
finite-dimensional local algebra whose conjugates meet an ambient compact set.

The characteristic polynomial of left multiplication is invariant under
conjugation, and its coefficients below the leading term are continuous in the
ambient algebra. Compactness therefore bounds those coefficients uniformly.
The proof chooses one nonzero scalar of small absolute value and rescales the
polynomial roots. Cayley–Hamilton and injectivity of the subalgebra inclusion
show that every scaled parameter is the root of a monic polynomial whose
coefficients have absolute value at most one.
`ConjugationDomain.exists_isCompact_conj_of_integral` supplies a compact set of
representatives in the subalgebra, which is semisimple by commutativity and
reducedness. Conjugation there is trivial, so the inverse scalar multiple of
this compact set bounds the original parameters.

This uses the compactness argument of Harish-Chandra,
*Admissible Invariant Distributions on Reductive \(p\)-adic Groups* (1999),
§4, Lemma 4.3 (Lemma 10), for the unit group of the commutative subalgebra.
