# Connected components of a simultaneous normalization

`Langlands.AlgebraicGeometry.normalizationComponents` proves
`NormalizationComponentsStatement` from `SimultaneousNormalizationInvariants`.
This is the finite étale scheme and geometric fibre description in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 5.1.2 (2),
printed p. 91. As in Ngô's proof, take the Stein factor of the normalized
family. Only properness and smoothness of the composite \(y\circ\xi\) are
needed from the hypotheses. The argument works over an arbitrary base.

## The Stein factor of a proper smooth morphism

For a proper smooth \(p:X\to S\), write its factorization as
\[
X\xrightarrow{g} Z\xrightarrow{e} S.
\]
Here \(Z\) is `p.normalization`, the relative normalization of \(S\) in
\(X\). The results in `Stacks.SteinFactorization` give properness and
geometric connectedness of \(g\) and the isomorphism
\(\mathcal O_Z\simeq g_*\mathcal O_X\). The map \(e\) is integral.
`finiteEtale_fromNormalization_of_smooth` shows that \(e\) is finite étale.
The following steps explain how the lemmas in `SmoothStein` prove this.

### Sections and components

Every fibre of an integral morphism is totally disconnected. Indeed, over
a subsingleton affine base the source is affine and all its primes are
maximal, by integrality and maximality of their contractions. Thus the
basic opens are constructible and stable under specialization, hence
clopen. They separate distinct points. Apply this argument over each
residue field and use the embedding of the fibre into the source.

In the fibre of \(p\) over \(s\), the image of a connected component under
\(g\) is consequently a single point. Conversely, the inverse image of
that point is connected by geometric connectedness of \(g\) and lies in
the fibre of \(p\). The embedding of this fibre into \(X\) therefore
identifies the component with that inverse image (`component`).

Given a section \(a:S\to X\), let \(D\) be the image of \(g\circ a\).
Its inverse image under \(g\) is precisely the union of the fibre
components meeting \(a\). This union is open by
`SectionComponent.flatFinitePresentationOpenness`, using smoothness for
flatness, local finite presentation and geometrically reduced fibres, and
properness for quasi-compactness and quasi-separatedness. Since \(g\) is a
closed surjection, \(D\) is open (`openSection`). It is also closed since
\(g\circ a\) is a section of a separated morphism.

### The scheme structure on the image

Write \(U=g^{-1}D\), \(r:U\to D\) for the restriction of \(g\), and
\(q:D\to S\) for the restriction of \(e\). There is a surjective section
\(b:S\to D\) of \(q\). Pulling \(r\) back along \(b\) gives a family over
\(S\) with connected field fibres that maps surjectively to \(U\) after
every field base change. Thus \(q\circ r\) is geometrically connected
(`connectedOfSection`). It is proper and smooth because \(U\) is clopen.

By `smoothProperConnectedGlobalFunctions`, pullback of sections along
\(q\circ r\) is an isomorphism over each affine open of \(S\). Pullback
along \(r\) is also an isomorphism on these sections by flat base change
of \(\mathcal O_Z\simeq g_*\mathcal O_X\) to \(D\). Cancelling shows
that \(q\) induces an isomorphism on sections over each affine open.
As \(q\) is affine, it is an isomorphism (`isoOfSection`). Its section
\(b\) is the inverse. Thus \(g\circ a\) is an open immersion
(`sectionImmersion`).

### The graph and descent

Base change the factorization along \(p\). The required isomorphism on
structure sheaves persists by flat base change. The diagonal section
of \(X\times_S X\to X\) now gives the graph
\(d=(1,g):X\to X\times_S Z\) as an open immersion (`graphImmersion`).
Composing with the smooth projection to \(Z\) gives smoothness of \(g\).
Smoothness of \(e\) follows by descent along the smooth surjection \(g\).

The graph is the pullback of the diagonal of \(e\) along
\(g\times_S 1_Z:X\times_S Z\to Z\times_S Z\). This map is flat,
quasi-compact and surjective, so the open immersion property descends to
the diagonal. Hence \(e\) is étale. Integrality and local finite type give
finiteness (`finiteEtale`).

## Geometric fibres

For any field point \(s\) of \(S\), the induced map \(g_s:X_s\to Z_s\)
is a base change of \(g\), hence surjective with connected fibres. Equal
images imply that the two points lie in one connected component of
\(X_s\). Conversely, a connected component has singleton image in the
totally disconnected \(Z_s\) (`onFibre`). Applying this to geometric
points and taking \(p=y\circ\xi\) gives precisely the claimed factorization
and component criterion.
