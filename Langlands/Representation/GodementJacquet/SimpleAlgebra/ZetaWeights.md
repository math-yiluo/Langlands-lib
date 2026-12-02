# Reduced norm weights of a simple algebra

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaWeights`
relates the determinant in the additive zeta integral to the discrete reduced norm
order. Let `B` be a central simple algebra of degree `n` over a finite extension
of `ℚ_p`, and let `q` be the residue cardinality. The function `simpleNormOrder`
on `Bˣ` is the order of the regular determinant divided by `n`, and `simpleWeight`
at `g` and `s` is the corresponding integer power of `q^(-s)`.

The identity `regularNorm_eq_reducedNorm_pow` follows from
`CentralSimple.norm_eq_reducedNorm_pow` by transporting the regular determinant
across the identity scalar base change. It makes the division in
`simpleNormOrder` exact when `dim B = n²`. The order is additive on products
of units. The scalar image of the specified uniformizer has order `n`, since
the regular determinant of a scalar is its `n²`-th power.

The regular determinant is continuous in the module topology. In a finite basis
it is the determinant of the left multiplication matrix, whose entries are
continuous linear functions of the algebra element. On units the regular
determinant takes values in the field units. The order and its integer quotient
are therefore continuous into the discrete integers.

The equality `reducedNormPower_eq_simpleWeight` uses the positive real branch
for powers of `q`. At exponent `n` the weight is the normalized absolute value
of the regular determinant, by `simpleWeight_degree`.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, use the normalized reduced norm as the weight in
the zeta integral in §3, printed pp. 29–31. In the proof of Proposition 4.4(3),
printed p. 51, they write the multiplicative measure as the additive measure
divided by the `n`-th power of the normalized reduced norm. The identity of
norms and the discrete order calculation above relate these exponents to the
Library's regular determinant convention.
