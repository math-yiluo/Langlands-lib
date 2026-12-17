# Shrinking an étale morphism along a prescribed lift

`Langlands.AlgebraicGeometry.etaleMarkedNeighborhood` proves
[`EtaleMarkedNeighborhoodStatement`](EtaleMarkedNeighborhood.md). The motivation
is the choice of a lift of the mark in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, proof of Proposition 5.5.1, p. 98. There the lift identifies
the fibre at infinity with a fixed torus. The argument below gives the general
scheme construction needed to isolate a lift for étale excision.

Let \(z:Z\to S\) be a closed immersion, \(e:E\to S\) étale and
\(a:Z\to E\) a lift of \(z\). Write \(p:P\to E\) and \(q:P\to Z\)
for the projections from \(P=E\times_S Z\). Then \(p\) is a closed immersion
and \(q\) is étale. The section \(s=(a,\mathrm{id}_Z)\) of \(q\) is an open
immersion. Indeed, the diagonal of an étale morphism is an open immersion,
so `MorphismProperty.hasOfPostcompProperty_iff_le_diagonal` allows us to
deduce this from the fact that \(q\circ s\) is the identity.

Since \(p\) is a closed embedding on points, the set
\[
 V=E\setminus p(P\setminus s(Z))
\]
is open. Injectivity of \(p\) and `Scheme.Pullback.range_fst` identify the
removed set with \(e^{-1}(z(Z))\setminus a(Z)\). Thus \(V\) has precisely
the required points and \(a\) factors through its inclusion by a map
\(t:Z\to V\). The composite \(V\to E\to S\) is étale.

Injectivity also gives \(p^{-1}(V)=s(Z)\). Because both \(s\) and the
inclusion of \(V\) are open immersions, `IsOpenImmersion.isPullback` turns
this equality of opens into a cartesian square of schemes. Pasting it with
the defining square of \(P\) gives a cartesian square with top map \(t\),
left map \(\mathrm{id}_Z\), right map \(V\to S\) and bottom map \(z\).
Consequently the projection \(V\times_S Z\to Z\) is the inverse of the
comparison isomorphism. This argument preserves the scheme structure of
\(Z\) even when it is nonreduced.

Finally, let \(U\to S\) be any open immersion with image complementary to
\(z(Z)\). Its closed complement lies in the support of \(\ker z\), since
`Scheme.Hom.support_ker` identifies that support with the closure of \(z(Z)\).
By `Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal`, the vanishing
ideal of the complement contains \(\ker z\). It is the kernel of the reduced
complement inclusion \(C\to S\), so `IsClosedImmersion.lift` factors this
inclusion through a map \(r:C\to Z\). Pasting the identity square on \(r\)
with the square over \(Z\) now identifies \(V\times_S C\to C\) with an
isomorphism by the same comparison argument.
