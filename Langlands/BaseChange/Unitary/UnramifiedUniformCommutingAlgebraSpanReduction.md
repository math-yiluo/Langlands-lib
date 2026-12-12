# Harish-Chandra's commuting algebra theorem from the Fourier image on fixed vectors

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUniformCommutingAlgebraSpanReduction`
and does not prove it.

## Statement

For a `RationalBorelModel` `M` with a `RationalRootModel` `RM` for `R`, the proposition is the
implication: if

- `UnramifiedUniformSelfIntertwinerCocycle R M RM` (the cocycle relation
  \(A(wv)=A(w)\circ A(v)\) on the stabilizer, see
  [UnramifiedUniformIntertwinerCocycle](UnramifiedUniformIntertwinerCocycle.md)),
- `UnramifiedUniformFixedVectorFourierImage R M RM` (on the vectors fixed by an open subgroup
  of the level, an operator commuting with the normalized self-intertwiners is the action of an
  element of the group algebra, see
  [UnramifiedUniformFixedVectorFourierImage](UnramifiedUniformFixedVectorFourierImage.md)),
- `RationalBorelModelWeylFinite R M RM` (the Weyl group `B.W` is finite, see
  [RationalBorelModelWeylFinite](RationalBorelModelWeylFinite.md)), and
- `UnramifiedUniformSelfIntertwinerOne R M RM` (the normalized self-intertwiner of the identity
  is the identity, see [UnramifiedUniformSelfIntertwinerOne](UnramifiedUniformSelfIntertwinerOne.md))

all hold, then so does `UnramifiedUniformCommutingAlgebraSpan R M RM`: at every unitary
unramified character \(\chi\), the uniformly normalized self-intertwiners \(A(w)\),
\(w\in W_\chi\), span the equivariant endomorphisms of \(I(\chi)\) (see
[UnramifiedUniformCommutingAlgebraSpan](UnramifiedUniformCommutingAlgebraSpan.md)).

## Mathematical background

The conclusion is Harish-Chandra's commuting algebra theorem in the form cited by Keys,
*Reducibility of unramified unitary principal series and class-1 representations*, Math. Ann.
260 (1982), §2, printed p. 398. The implication isolates the analytic input, the surjectivity of
the Fourier transform (Silberger, *Introduction to harmonic analysis on reductive p-adic
groups*, 1979, Lemma 5.5.3.4 and Theorem 5.5.3.2, pp. 347–348), from the algebra that turns it
into the spanning statement: by the cocycle relation and the normalization of the identity,
\(w\mapsto A(w)\) is a representation of the finite group \(W_\chi\), and the double
commutant theorem for its semisimple group algebra identifies the endomorphisms commuting with
the image of \(G\) with the span of the \(A(w)\).
