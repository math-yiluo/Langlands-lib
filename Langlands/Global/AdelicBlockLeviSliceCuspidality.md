# Cuspidality of block slices of a standard Levi

Let \(M\) be a standard block Levi of \(\mathrm{GL}_n\) over a number field
and let \(\iota_i\) insert the \(i\)-th general linear factor. The statement
`AdelicBlockLeviSliceCuspidalityStatement` says that if \(f\) is continuous,
left \(M(F)\)-invariant and has zero proper parabolic constant terms, then
the function \(x\mapsto f(\iota_i(x)m)\) has zero proper parabolic constant
terms for every \(i\) and every \(m\in M(\mathbb A_F)\).

The proof presents a proper parabolic of the \(i\)-th factor by a dynamic
cocharacter and composes that cocharacter with `blockLeviBlockInclusion`.
Projection to the \(i\)-th factor shows that the resulting parabolic of
\(M\) is proper. On every test scheme, projection to a different factor
sends the dynamic unipotent subgroup into that of the trivial
cocharacter. This forces all other blocks to be identities and identifies
the radical of the Levi parabolic with the inserted block radical.

Both radical quotients come from the same smooth connected unipotent
group. The projection induced by its identity morphism transports the
normalized quotient probability by
`measurePreserving_radicalQuotientProjection`. Left rational invariance
allows the integrands to descend to the quotients. The integral identity
then identifies the slice constant term at \(x\) with the full Levi
constant term at \(\iota_i(x)m\), which vanishes by hypothesis.

The proof combines the all-test block inclusion in `BlockCharacterProof`,
dynamic parabolic and radical comparison in
`AffineWeilParabolicRadicalTransportProof`, and normalized quotient
measure transport in `AdelicRadicalQuotientProjection`.
