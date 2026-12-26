# The elliptic coefficient for an inner form

`regularCoefficient` proves
[`RegularCoefficientStatement`](RegularCoefficient.md). Let \(S\) be a regular
setting for \(G\) and suppose its quasi-split form \(J\) has a dual model with
matrix L-group \(L\). The elliptic triples for \(L\) have a section, and each
triple \(A\) admits coefficient coordinates. For every such choice \(C\) and
every choice \(b\) for the endoscopic group \(H\), the two positive factors are
\(\tau(G)=\texttt{groupTau}\ S.a\) and \(\tau(H)=\texttt{groupTau}\ b\).
The coefficient is

\[
  A.D.\mathrm{value}(C)
    = \tau(G)\,\tau(H)^{-1}\,|\mathrm{Out}(A.D)|^{-1}.
\]

Here the outer automorphisms are those of the matrix datum. This is the
dual-centre comparison for the coefficient in Kottwitz (1986), §§9.3–9.4.

## Proof

[`CentreModels`](CentreModels.md) constructs centre models for \(L\) and for
the extension of the triple. Invariance under a change of centre model gives
the two factors for every choice of coordinates, initially with \(J\) in the
ambient factor. [`TripleSection`](TripleSection.md) chooses representatives
of the equivalence classes and equips them with coordinates. Its lemma
`regularCoefficient_of_groupTau` reduces the result to
\(\texttt{groupTau}\ a_J=\texttt{groupTau}\ S.a\) for every choice \(a_J\)
for \(J\).

For this equality we use the inner-twist argument of
[`regularFibreCount_of_inputs`](../RegularFibreCountProof.md).
`Singular.GeometricTwist.geometricTwist` shows that the given identification
over the algebraic closure is geometrically inner. `Singular.innerFundamental`
then identifies the algebraic fundamental groups at \(a_J\) and \(S.a\)
by a Galois-equivariant integral linear equivalence. Its equivariance makes
it an equivalence of the representations `centreAction`. Pullback along that
equivalence preserves the order of the component group of the fixed dual
centre and the order of `kerOne`. The equality of `tauOne` from
`Singular.centreTransport` thus gives the required equality of `groupTau`,
with the direction reversed because pullback is contravariant.
