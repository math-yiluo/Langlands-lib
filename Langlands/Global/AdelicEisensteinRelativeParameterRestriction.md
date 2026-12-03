# Relative imaginary parameters on the norm-one group

Let \(P\) be a parabolic of a connected reductive group \(G\) over a number
field, with its closed embedding, Levi and split torus data supplied by a
`ParabolicRootPresentation`. The groups \(G\), \(P\) and its Levi \(M\)
are affine and locally of finite type. Let \(A\) be the split component of
\(M\) and \(T\) the presentation's maximal \(F\)-split torus in \(G\).
The maps `r.data.f` from \(A\) to \(T\) and `r.data.i` from \(T\) to
\(G\) have monomorphism instances on the underlying schemes. The relative
Weyl group has a `Fintype` instance. The map
`eisensteinRelativeParameterProjection` subtracts the pullback of the
ambient coordinate from a real parabolic parameter. Its value lies in
`relativeParameterSpace`, the kernel of restriction to the lifted ambient
split component. The projection fixes `parabolicModulusRealParameter`.
Indeed the lift of the ambient split component into \(P\) is central in
\(P\), so the restriction of the adjoint determinant character of \(P\) to
that lift is zero.

`EisensteinRelativeParameterRestrictionStatement` uses a compact subgroup
with Iwasawa coverage for \(P\), an inducing function \(\phi\) with the
half-modulus equivariance under the Levi split component, and a
pointwise continuation \(E(\lambda)\) meromorphic in linear coordinates
with a holomorphy domain containing all imaginary parameters. On the
regular parameters beyond a threshold, \(E(\lambda)\) agrees with the
Eisenstein series of \(\phi\) at that compact. If \(x\) is a real parameter
and \(y\) its projection, then \(E(iy)\) is left invariant under the positive
split centre of \(G\), and
\[
E(iy)(g)=E(ix)(g) \qquad (g\in G(\mathbb A)^1).
\]

## Proof

For centre invariance, the proof factors the canonical split component
through the Levi. The relative condition forces the restriction of \(iy\)
to this lift in \(P\) to vanish. The split-centre covariance identity for
the continued series therefore evaluates to the character of the zero
parameter, which is \(1\).

For equality on \(G(\mathbb A)^1\), the difference \(ix-iy\) is the pullback
of an imaginary ambient parameter. The ambient shift identity for the
continued series expresses \(E(ix)\) as \(E(iy)\) multiplied by the power
of the corresponding ambient character. The ambient character logarithm
vanishes on \(G(\mathbb A)^1\), so that power equals \(1\) there.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics
426 (2023), 109107, journal pp. 5–6, gives the character logarithms, the
norm-one group and the relative and ambient splitting. The definition of
the parameter twist is on journal p. 9. For the translated Eisenstein
factor in Lemma 7.4 (journal pp. 31–32), write \(v\) for the ambient
coordinate of \(x\) and \(y\) for the relative projection. For
\(g\in G(\mathbb A)^1\), the logarithm of \(g\exp Z\) is \(Z\), with
\(\exp Z\) the central point used on journal p. 25. The ambient shift
identity at \(g\exp Z\) and the split-centre invariance of \(E(iy)\) give
\[
E(ix)(g\exp Z)=\exp(i\,v(Z))\,E(iy)(g).
\]
Thus for each fixed \(Z\), the wave-packet integral can keep the original
spectral coordinates by including \(\exp(i\,v(Z))\) in its coefficient.
