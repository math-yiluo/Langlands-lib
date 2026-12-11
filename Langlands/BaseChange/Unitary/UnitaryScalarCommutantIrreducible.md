# Unitary principal series with scalar commuting algebra

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnitaryScalarCommutantIrreducible`
and does not prove it.

## Statement

Let `M : RationalBorelModel k B` be a rational Borel model of an unramified connected reductive
group over the nonarchimedean local field \(k\), with \(G\) a locally compact topological group
(see [SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)). For every
unitary unramified character `χ : B.UnramifiedCharacter`, if every `G`-equivariant linear
endomorphism of the principal series `B.principalSeries χ` (an element of `Endomorphism χ`) is
a complex multiple of the identity, then `B.principalSeries χ` is irreducible.

The model `M` is an unnamed parameter: it records that the statement concerns the
point group of an unramified connected reductive group with its Borel data, which is where the
cited results apply; the conclusion is phrased through `B` alone.

## Source

Casselman, *Introduction to the theory of admissible representations of p-adic reductive
groups* (draft, 1995):

- Proposition 3.1.1 (PDF p. 32): the restriction of a parabolically induced representation to
  the maximal compact subgroup \(K\) is the representation of \(K\) induced from \(K\cap P\);
  for an induced character this is admissible.
- Proposition 3.1.4 (PDF p. 33): normalized induction of a unitary representation is unitary.
- Proposition 2.1.14 (PDF p. 22): a unitary admissible representation is a direct sum of
  irreducible admissible unitary representations.

Hence for unitary \(\chi\) the principal series \(I(\chi)\) is a nonzero direct sum of
irreducible subrepresentations. The projection onto one summand along the others is an
equivariant endomorphism; if all endomorphisms are scalar, that projection is \(0\) or the
identity, so there is exactly one summand and \(I(\chi)\) is irreducible. Keys,
*Reducibility of unramified unitary principal series and class-1 representations*, Math. Ann.
260 (1982), §2, p. 399 (PDF p. 3), computes the commuting algebra \(C(\lambda)\) of a unitary
unramified principal series (of dimension \((W_\lambda:W')\) by Silberger's theorem, and
isomorphic to the group algebra of the \(R\)-group); the present statement is the step that
turns a one-dimensional commuting algebra into irreducibility.
