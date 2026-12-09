# Decomposition of a determinant-twisted trace by slope chambers

Let \(F\) be a finite extension of \(\mathbf Q_p\), let
\(G=\mathrm{GL}_{n+1}(F)\), and let \(\rho\) be an admissible complex
representation of \(G\). For a continuous character
\(\kappa:F^\times\to S^1\), take a nonzero complex-linear endomorphism \(A\)
with \(\rho(g)A=\kappa(\det g)A\rho(g)\) for every \(g\in G\).
The theorem `compactJacquetChamberTrace` writes the trace twisted by \(A\) of
a Schwartz–Bruhat test as a sum over ordered positive block shapes. Each term
integrates the determinant-weighted normalized constant term against the
twisted character density of the corresponding normalized Jacquet module on
its slope chamber with ambient regularity. The ambient Haar measure gives the
standard maximal compact subgroup volume one. Each Levi Haar measure gives
the product of the block maximal compact subgroups volume one.

The hypotheses include admissibility of every normalized Jacquet module.
The ambient density represents the trace twisted by \(A\), and each Jacquet
density represents the trace twisted by the descended endomorphism
`kappaNormalizedJacquetEnd`. These densities are locally constant at ambient
and blockwise regular semisimple elements, respectively. Local constancy
provides the character values used by `compactJacquetChamberIntegral`.
The single-chamber identity at this Haar normalization is
`compactJacquetChamberIntegral_of_characterFunctions`, which writes each
positive block size as a successor to use that comparison.
`IsTwistedCharacterFunction.apply_haar` transports the density identity to
any Borel measurable-space instance, in particular the product measurable
space on the Levi. Local integrability of each density and compact support
of the test or its constant term give integrability on the chambers. The finite
disjoint family of ambient chambers covers the regular semisimple set, which
has full Haar measure. Its integrals sum to the trace by the character-density
identity.

The chamber decomposition is the determinant-weighted version of the
decomposition by contracting parabolics in Clozel, *The fundamental lemma for
stable base change*, §2.1, proof of Proposition 2.1, pp. 261–262.
