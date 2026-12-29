# Heights detected by connected unitary twists

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
pp. 63–65, uses a quotient of local height lattices and the exponential
of an imaginary linear form on that quotient. An additive real-valued
map kills torsion, so these exponentials detect the height only modulo
torsion. This module establishes two facts about that coarser invariant
for the ordinary nonarchimedean source.

Write \(Q\) for `SourceHeightQuotient C`. The valuation lattice has the
integral basis obtained by restricting scalars on the standard real
basis. Finite generation passes to \(Q\), so its torsion submodule is
finitely generated and finite. `SourceFreeHeight C` is the quotient of
\(Q\) by this submodule. Each fibre of `sourceFreeProjection` is contained
in a translate of the torsion submodule and hence is finite.

On any free abelian group \(B\), `exists_expHeightCharacter` writes
an arbitrary circle-valued character as \(b\mapsto\exp(i\ell(b))\).
Choose arguments of the values on a basis, extend by integral linearity
and check equality on that basis. For each \(b\in B\),
`heightFrequency b` is the character \(\ell\mapsto\exp(i\ell(b))\)
of the additive group of real-valued homomorphisms. Unitary characters
separate elements of \(B\), so the lifting result makes these frequencies
distinct. Independence of monoid homomorphisms over a field gives linear
independence over the complex numbers. Applying this to the finitely
generated torsion-free quotient gives `sourceFreeHeight_independent`.
This argument does not require a splitting of the original height quotient.
