# Comparison of discrete valuations over a henselian Galois base

A positive power of an integer-valued valuation defines the same valuation ring. Conversely, `integerValuation_exists_pos_pow_of_isEquiv` compares equivalent integer-valued valuations when the base normalization is surjective. A preimage of `WithZero.exp 1` determines the positive integral exponent, and its powers represent all nonzero values of the base normalization.

`integerValuation_isEquiv_of_comap_isEquiv` compares integer-valued valuations on a possibly infinite Galois extension. Suppose their restrictions are equivalent to a surjective integer-valued valuation with henselian valuation ring. For each upper element the proof takes a finite Galois subextension containing it, realizes the restricted valuations as real valuations, and applies `realValuation_isEquiv_of_comap_isEquiv`. Real realization preserves the valuation ring, so the resulting equivalence gives the same inequality at the original element.

`integerValuation_invariant_of_henselian` compares an upper valuation with its pullback by a Galois automorphism. The pullback has the same restriction. Equivalence of the two integer valuations implies equality when both are surjective.
