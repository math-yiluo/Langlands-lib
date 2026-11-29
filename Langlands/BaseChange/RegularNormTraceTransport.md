# Transport on regular norm-determinant tests

`HasRegularNormTraceIdentity σ l τ μF μR D` has the following inputs: a
field \(F\) and a commutative \(F\)-algebra \(R\), each with a topology
making it a topological ring, such that the group \(\mathrm{GL}_n(R)\) is
Hausdorff, locally compact and totally disconnected; an \(F\)-algebra
automorphism `σ` of \(R\); a natural number `l`; a complex representation
`τ` of \(\mathrm{GL}_n(R)\); a fixed Borel measure `μF` on
\(\mathrm{GL}_n(F)\); a fixed Haar measure `μR` on \(\mathrm{GL}_n(R)\);
and a prescribed complex function `D` on Schwartz–Bruhat tests of
\(\mathrm{GL}_n(F)\). Both groups carry their Borel measurable structures.
The three conditions on \(\mathrm{GL}_n(R)\) are hypotheses and do not
follow from the others: Schwartz–Bruhat tests are compactly supported
locally constant functions on an arbitrary topological space. Only `μR` is
assumed to be a Haar measure. The measure `μF` enters through
`AreConcordant`, which itself quantifies over Haar measures on the
centralizers; the Haar specialization on the lower group is available when
`D` is supplied as a sum of ordinary traces. The predicate asserts that a
single admissibility witness for `τ` and a single `σ`-intertwiner give
\[\operatorname{tr}\bigl(\tau(\varphi)A\bigr)=D(f)\]
for the measure `μR` and all concordant pairs \((\varphi,f)\) with \(\varphi\)
`σ`-regularly supported, \(f\) regularly supported, and the determinant of
every point of the support of \(f\) in the image of the norm from \(R\).

`HasRegularNormTraceIdentity.of_algEquiv` changes the upper algebra. Let
\(R\) and \(S\) be commutative \(F\)-algebras with topological ring
structures such that both \(\mathrm{GL}_n(R)\) and \(\mathrm{GL}_n(S)\)
are Hausdorff, locally compact and totally disconnected, and such that the
structure maps \(F\to R\) and \(F\to S\) are continuous. Let
\(e : R \simeq S\) be an \(F\)-algebra isomorphism, continuous in both
directions, with \(e\circ\sigma=\sigma'\circ e\), and let \(\kappa\) be the
induced isomorphism \(\mathrm{GL}_n(R)\simeq\mathrm{GL}_n(S)\). Let `τ` be
equivalent to the pullback of `τ'` along \(\kappa\). Then the identity on
\(S\) for `τ'`, `μF`, a Haar measure `μS` and `D` gives the identity on
\(R\) for `τ`, the same `μF` and `D`, and the upper measure
`μS.map κ.symm`, whose pushforward along \(\kappa\) is `μS`. The proof
applies the identity on \(S\) to \(\varphi\circ\kappa^{-1}\) with the same
\(f\) and the same value \(D(f)\). The matching condition pulls back by
`areConcordant_pullback_ringEquiv`. Norm association carries regular
support to the transported test. Algebraic norm invariance
(`normUnitsRange_algEquiv`) identifies the two norm images. Pullback of the
intertwiner and the supplied representation equivalence identify the
twisted traces by `twistedDistribution_comp_equiv`. The lower measure and
the lower functional, which can be a finite sum of characters, are fixed.

`HasRegularNormTraceIdentity.of_comp_algEquiv` is the variant in which both
upper representations are pullbacks from other groups, under the same
hypotheses on \(R\), \(S\), the two general linear groups, the structure
maps and \(e\). Given monoids \(G\) and \(H\), representations `ρ` of
\(G\) and `ρ'` of \(H\), a homomorphism \(c : G\to H\), an equivalence of
`ρ` with the pullback of `ρ'` along \(c\), and homomorphisms
\(\psi : \mathrm{GL}_n(R)\to G\), \(\psi' : \mathrm{GL}_n(S)\to H\) with
\(c\circ\psi=\psi'\circ\kappa\), it constructs the needed equivalence of
\(\rho\circ\psi\) with the pullback of \(\rho'\circ\psi'\) along
\(\kappa\), and has the same conclusion for `μS.map κ.symm`.

The proof uses the same change of variables as
`ellipticTraceIdentity_transport`, with regular support, a fixed lower
measure and functional, and the upper Haar measure transported along the
isomorphism. Henniart–Lemaire, *Changement de base et induction automorphe
pour \(\mathrm{GL}_n\) en caractéristique non nulle* (2011), I.2.5, printed
p. 17, fix Haar measures on both ambient groups; the lower measure
parameter here is more general, and the spectral comparison applies the
predicate with Haar measures on both groups.
