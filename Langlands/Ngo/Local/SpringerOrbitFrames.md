# The regular section and its local frames

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, p. 42,
Lemma 3.3.1, uses the description of the regular quotient in §2.2.
The following construction isolates the local conjugacy step of this
argument for a general action on a scheme \(Z\) over \(S\).

Suppose that the orbit map of \(\epsilon:C\to Z\) factors through an
open \(U\) as a smooth surjection. Fix a parameter \(a\) on the disc
with values in \(C\). The translates of \(\epsilon(a)\) factor through
the orbit map, so all of them belong to \(U\). For a flat group locally
of finite presentation on the disc, `regularSection` gives a natural
point of the regular Springer functor. Its underlying Grassmannian
point is the trivial framed torsor. Naturality follows from `Picard.map_unit`.

Now let \(\chi:Z\to C\) be invariant with \(\chi\epsilon=1_C\), and
suppose \(C\) is separated over \(S\). The theorem `localFrames` applies
to every regular framed section over an arbitrary coefficient algebra.
Pull back the smooth surjection onto \(U\) along the map from the torsor
given by this section. The resulting scheme is fppf and surjective over
the disc. Over it we have a torsor point \(v\) and a pair \((g,c)\) for
which the section at \(v\) is \(g\epsilon(c)\). Applying \(\chi\)
recovers \(c\), while `SpringerDatum.Sections.invariant` identifies the
same value with the pullback of \(a\) by agreement on the punctured
disc. The point \(g^{-1}v\) is therefore a reference frame. This argument
gives local frames on the disc itself.
