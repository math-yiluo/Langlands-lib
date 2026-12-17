# The canonical basis of the branch quotient

`Langlands.Ngo.LinearSpringer.branchBasis` proves `BranchBasisStatement`,
the calculation on groups of points in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §3.6.2, p. 46.
Let \(k\) be any field and \(P\in k[[t]][X]\) monic of positive degree
and separable over \(k((t))\). Write \(B=k[[t]][X]/(P)\),
\(E=k((t))[X]/(P)\), \(D=B^\flat\) for the normalization of \(B\)
in \(E\), and \(C=\pi_0(\operatorname{Spec}D)\).

## The exact sequence and its coordinates

Viewing both unit groups by their images in \(E^\times\), we obtain
\[
  1 \longrightarrow D^\times/B^\times
    \longrightarrow E^\times/B^\times
    \longrightarrow E^\times/D^\times
    \longrightarrow 1.
\]
The geometric identification of the kernel with the points of the
neutral component of the local Picard group is separate.

`spectralNormalization` decomposes \(E\) into fields and \(D\) into
their valuation rings. It supplies the normalized valuations indexed
by the finite set \(C\), together with surjectivity and the description
of their common kernel as \(D^\times\). In `quotientBasis` the first
isomorphism theorem gives \(v:E^\times/D^\times \simeq \mathbb Z^C\).
Written additively, this is a \(\mathbb Z\)-linear equivalence.
`Module.Basis.ofEquivFun` transports the coordinate basis along its
inverse, so the coefficient of \([x]\) at \(c\) is \(v([x])(c)\).
`unitDevissage` gives the inclusion \(B^\times\subseteq D^\times\)
and descends the same valuations to a surjection
\(w:E^\times/B^\times\to\mathbb Z^C\). Thus \(w\) agrees with \(v\)
on representatives and its kernel is the image of \(D^\times\).

## Which representatives give a basis vector?

For the intrinsic description of this basis, fix a component \(c\).
Pulling back the maximal ideal of the corresponding valuation ring by
the surjective projection gives a maximal ideal \(\mathfrak m_c\) of
\(D\). Every prime on the component comes from this same factor, by the
description of the spectrum of a finite product. It is therefore
contained in \(\mathfrak m_c\), proving uniqueness of the closed point.

Every representative of the basis vector at \(c\) has valuation one
there and zero on the other components. Its coordinates lift to a
uniformizer times a unit in the selected factor and to units in all
other factors. Divisibility in the product holds coordinate by
coordinate, so the lift generates \(\mathfrak m_c\).

Conversely, choose a representative of the basis vector and let \(b\)
be its lift. Suppose \(x\in E^\times\) lifts to another generator \(a\)
of \(\mathfrak m_c\). Equality of the ideals gives \(b=as\) and \(a=bt\)
for some \(s,t\in D\). In \(E\) we can cancel \(a\) from \(a=ast\)
because its image is \(x\). Injectivity of \(D\hookrightarrow E\) gives
\(st=1\) in \(D\), even when \(D\) has zero divisors. Thus \(s\) is a
unit and \(x\) represents the same basis vector. This characterizes the
vector independently of the choice of uniformizers.
