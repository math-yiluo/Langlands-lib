# Pair denominators of heads of twisted products

Module `Langlands.Representation.NormalizedIntertwining.SubblockPairPolynomials`.

`hasRefinedPairPolynomials_of_isLanglandsHead` derives the hypothesis
`HasRefinedPairPolynomials F ψ ν B S J δ v` of `refinedSubblock_cleared_eq_of_pairs` from the
Langlands classification. The blocks `δ_{i,k}` are assumed irreducible. For each `i`, and for
every choice of multisegments `a_k` with `a_k` the multisegment of `δ_{i,k}`
(`Multisegment.IsLanglandsHead`), the multisegment of `J_i` is assumed to be
`∑_k a_k[v_{i,k}]`. Under these assumptions the Rankin–Selberg polynomial of `(J_i, J_j^∨)`
is, at `q^{-z}`, the product over `a`, `b` of the polynomials of `(δ_{i,a}, δ_{j,b}^∨)` at
`q^{-(z + v_{i,a} - v_{j,b})}`.

This is the multiplicativity of Rankin–Selberg L-factors of Langlands quotients
(Jacquet, Piatetski-Shapiro and Shalika, *Rankin–Selberg convolutions*, Theorem 9.5),
combined with the description of the contragredient of a Langlands quotient by the dual
multisegment (Zelevinsky, *Induced representations of reductive p-adic groups II*, and
Mœglin–Waldspurger 1989, Remark I.2 (5)).

## Proof

The first part of the module repeats the segment-level material that the module
`RefinementPairPolynomials` keeps private: the polynomial of a pair of segment heads, its
characterization by any pair of isomorphic copies, the product over two multisegments, and
its behaviour under real twists and sums. The certified polynomial of a pair of Langlands
quotients is the product over the segments of the two multisegments
(`squareIntegrableDataLFactor` with the ordered square-integrable conversion).

Duality of segments commutes with twisting up to the sign of the exponent: the dual of
`Δ[x]` is `Δ^∨[-x]`, because the dual segment starts at the dual of the last member and
`dualDatum_twist` reverses the twist. Hence the dual of `∑_k b_k[v_{j,k}]` is
`∑_k b_k^∨[-v_{j,k}]`.

Given `i` and `j`, choose multisegments `a_k` of `δ_{i,k}` and `b_l` of `δ_{j,l}`
(`multisegmentHeadExhaustion`). By hypothesis `∑ a_k[v_{i,k}]` is the multisegment of
`J_i` and `∑ b_l[v_{j,l}]` that of `J_j`. By `Multisegment.IsLanglandsHead.contragredient`,
`∑ b_l^∨[-v_{j,l}]` is the multisegment of `J_j^∨` and `b_l^∨` that of `δ_{j,l}^∨`. Expanding
the product polynomial over the two sums and removing the twists turns the polynomial of
`(J_i, J_j^∨)` into the product of the polynomials of `(a_k, b_l^∨)`. These are the
polynomials of `(δ_{i,k}, δ_{j,l}^∨)`, evaluated at `z + v_{i,k} - v_{j,l}`.

## The existential form

`hasRefinedPairPolynomials_of_exists_isLanglandsHead` gives the same conclusion from one family
of multisegments for each block: for every `i` there are `a_k` with `a_k` the multisegment of
`δ_{i,k}` for every `k` and `∑_k a_k[v_{i,k}]` the multisegment of `J_i`. No irreducibility of
the `δ_{i,k}` is assumed. The proof is the one above, with the given families in place of the
chosen ones.
