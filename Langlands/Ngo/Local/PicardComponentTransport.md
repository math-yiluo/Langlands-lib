# Transport on the two geometric Picard component groups

`Langlands.Ngo.Local.PicardComponentTransportStatement` gives a
naturality argument for the geometric groups of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.9.1–7, with the choice
of cameral point of §3.7.3 and the arithmetic comparison of §8.2.4
in mind. It describes how comparisons of valuations and centre
classes pass to the geometric quotients.

Work over an algebraically closed field \(K\). For smooth affine
commutative models \(J,G\) over the disc, give their geometric
Picard groups \(H,B\) the topologies from ind-scheme presentations
and assume continuity of translations. The intended models are
the neutral and full regular centralizer. Let \(p:H\to B\) be a
continuous homomorphism inducing a surjection \(g:X\to Y\) of
component groups. Write \(u_0\) for the map from loops in \(J\) to
\(X\) via the framed trivial torsor.

Use two descriptions \(e:X\simeq M\) and \(e':X\simeq M'\) by
cocharacter coinvariants for inertia homomorphisms \(\pi,\pi'\).
Suppose each identifies the kernel of \(g\) with the image of the
corresponding `centreToCoinvariants` map \(c,c'\), and computes the
classes of loops by functions \(v_0,v_1\). Let \(S\) act on the set of
loops and \(Z\) on the set of centre components. Assume a homomorphism
\(m:M\to M'\) satisfies
\[
  v_1(Sx)=m(v_0(x)),\qquad c'(Zz)=m(c(z)).
\]

The conclusion gives unique endomorphisms \(U,V\) of \(X,Y\) satisfying
\(Uu_0=u_0 S\) and \(Vg=gU\). They transport the two identifications
and the centre maps. For any endomorphism of the cocharacter lattice
inducing \(m\), the two maps from that lattice to \(Y\) intertwine it
with \(V\). Both component endomorphisms are bijective if \(m\) is
bijective and \(Z\) surjective. Continuous endomorphisms of the actual
geometric groups acting by \(S\) on loop representatives in \(H\) and
commuting with \(p\) induce exactly this pair.

For a change of cameral point the loops stay fixed and the
identifications change. For a Frobenius lift the two identifications
can agree and the loops change. In either use, the hypotheses on
valuations and centre classes are where the corresponding cameral
transport formulas enter. The construction of a geometric Frobenius
map on the underlying functors is separate.
