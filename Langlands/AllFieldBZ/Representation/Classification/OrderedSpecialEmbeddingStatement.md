# Embedding in an ordered product of special representations

`Langlands.AllFieldBZ.Classification.OrderedSpecialEmbeddingStatement F T`
states that every irreducible smooth complex representation of positive rank
over a nonarchimedean local field embeds in a normalized upper-parabolic
induction of special representations in weakly increasing order of real
exponent. The field has universe `uF`. Segment representatives, the given
representation and the product blocks all have carrier universe `max uF uV`.
The product datum includes the equality of the sum of the segment degrees
with the ambient rank. Its blocks are actual irreducible heads of increasing
cuspidal segment inductions, and the embedding is an injective intertwiner.
For each supplied scalar character `ω_i`, the ordering uses

\[
   \log |\omega_i(\varpi)|/\deg\Delta_i = -e_i\log q
\]

where `e_i` is the real exponent, `ϖ` the chosen uniformizer and `q` the
residue cardinality. The left side is weakly decreasing. No uniqueness,
analytic classification or square-integrability conclusion is asserted.
This module states the embedding result without proof.

## Origin of the formulation

Rodier, *Représentations de GL(n,k) où k est un corps p-adique*, §4.1 and
§4.3, Theorem 3 and Proposition 13, printed pp. 210–212, `rodier-1982-gln`,
SHA-256 `389a9155f59022f5f5403bf568216f66b407b6d47e98221d115dcd85e076c8fc`,
describes the quotient convention for products of `L(Δ)`. Zelevinsky,
*Induced representations of reductive p-adic groups II*, §9.1, Proposition
9.4 and Theorem 9.7(a), pp. 197–199, `zelevinsky-1980-induced-ii`, SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`,
gives the individual quotients, duality and unlinked product irreducibility.

To see the order convention, apply quotient exhaustion to the smooth dual.
Precedence strictly increases the centre of a segment on its twist line.
An adjacent strict inversion of decreasing exponent in an allowed quotient
order therefore involves unlinked segments, whose factors commute by
irreducibility and equality of constituents under permutation. Sorting and
dualizing gives an embedding, with each block dual again special and the
exponents negated. This is a derived formulation for arbitrary characteristic.
Rodier invokes the square-integrable classification on p. 212. Using this
embedding to derive that classification requires an independent argument
for the embedding, for instance by sorting actual cuspidal words and
extracting their consecutive runs.
