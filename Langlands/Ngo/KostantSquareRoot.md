# A Kostant pair from a square root of the twisting line

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3 and
Lemma 2.2.5, pp. 31–32, uses a lift of the squaring homomorphism to
turn the Kostant section into a section of the quotient after choosing
a square root. `Langlands.Ngo.KostantSquareRootStatement` expresses the
construction on a scheme with a fixed parameter. This file states its
existence and proves the frame identities and the specialization of
the input data to a twisted Kostant pair.

## Equivariance

Write \(V\) for the space with a left action of \(G\), and \(C\) for the
base. In `Hitchin.SquareAction`, the characteristic map
\(\chi:V\to C\) is invariant under \(G\) and equivariant for dilations.
Dilations on \(V\) commute with \(G\). For the section \(\epsilon\) and
the cocharacter \(\lambda\), the extra identity on all test schemes is
\[
  \epsilon(r^2\cdot x)=\lambda(r)\cdot(r^2\cdot\epsilon(x)).
\]
`ToralTwist.KostantPair.squareAction` supplies these data in good
characteristic from the twisted pair, its compatible dilation data
and the descended principal cocharacter. The two equivariance
identities follow from `ToralTwist.KostantPair.dilation` and
`ToralTwist.KostantPair.square` by writing dilation in terms of
multiplicative group points.

## The section in line frames

Suppose \(G\) is flat and locally of finite presentation over \(S\).
Fix an isomorphism \(\theta:L\otimes L\simeq D\) of line bundles, line
twists \(M,N\) of \(V,C\) by \(D\), and a section \(a\) of \(N\).
`LineFrame.square` induces a frame \(e^2\) of \(D\) from any frame \(e\)
of \(L\) on a test scheme. Pullback respects this construction by
functoriality of tensor trivializations. The change of frame acts once
in each tensor factor, so the transition unit for the induced frames
is the square of the original unit.

The statement asserts that `Hitchin.SquareAction.Section` is inhabited.
It consists of a Higgs pair with a left fppf \(G\)-torsor and field
\(\phi\) valued in \(M\), together with points \(p_e\) of the torsor
natural under restriction. If \(r\) changes coordinates from \(e\)
to \(e'\), then \(p_{e'}=\lambda(r)p_e\). In the induced frame,
\[
  \phi(p_e)_{e^2}=\epsilon(a_{e^2}).
\]
These equations describe extension of structure group along
\(\lambda\) in the left action convention. The twisted characteristic
is \(a\). The invariance needed to define it is proved by applying
invariance in line charts to the two universal projections.

For every dilation-stable open \(O\) in \(V\) containing the section
image, the image in \(S\) of the locus where the field belongs to the
twist of \(O\) is all of \(S\). For a \(G\)-stable regular open this
is the regularity condition on the Higgs pair. To apply it one must
separately verify stability and inclusion of the section image.
