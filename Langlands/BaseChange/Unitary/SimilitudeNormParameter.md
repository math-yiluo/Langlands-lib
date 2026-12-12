# Stable parameters for ordered norms

`SimilitudeStablyConjugate.map` applies a group-scheme homomorphism to a
geometric conjugacy using naturality of extension to the algebraic closure.
`stablyConjugate_weilUnit_iff` reflects conjugacy along the diagonal of the
Weil restriction. Over the algebraic closure \(\Omega\), an embedding of the
extension field into \(\Omega\) induces evaluation on \(L\otimes_k\Omega\).
This evaluation retracts the diagonal map, so it sends an upper geometric
conjugator to a lower one.

`iterate_weilGenerator` computes each iterate of the generator using its
action on tensor coefficients. `similitudeOrderedNorm_twistedConj` proves the
conjugation identity by induction on the length of the ordered product.
Before using the period, the last conjugating factor is the corresponding
iterate of the twisting automorphism. The period makes that factor the
original conjugator.

These are group-scheme identities used to organize the terms over the
common stable parameter in Clozel, *The fundamental lemma for stable base
change*, Duke Math. J. **61** (1990), pp. 288 and 291, (6.14) and (6.20).
