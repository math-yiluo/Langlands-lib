# Normalized parabolic comparisons for regular Ext

In `Langlands.Aubert.General.RationalPointFamily`, `BernsteinParabolicMaps`
packages four natural isomorphisms. For a standard parabolic $P$ with Levi
$M$ and opposite $Q$, write $i,j$ for normalized inductions from $P,Q$,
$r,s$ for their respective normalized Jacquet functors and $B,b$ for
cohomological duality on the group and Levi. In ordinary composition order
the four maps have types

$$
 i b \simeq B j^{op},\qquad j b \simeq B i^{op},\qquad
 r B \simeq b r^{op},\qquad s B \simeq b s^{op}.
$$

`RationalBernsteinParabolicStatement` asks for such maps for every standard
Levi scheme of a connected reductive group over a nonarchimedean local field,
using the functors of `Connected.Finite` on smooth complex representations
of finite length. The point group of the Levi scheme is identified with the
literal Levi by the homeomorphism in `FiniteParabolic`. The two instances
of `rationalBernsteinAction` use the original split torus and its map into
the Levi, and degreewise finiteness for the group and Levi respectively.

`BernsteinParabolicMaps.ofComparison` gives an explicit construction given
comparisons $B\simeq A V$ and $b\simeq a v$. Here $A,a$ are covariant and
$V,v$ contravariant. It takes comparisons exchanging $P,Q$ for the covariant
functors, preserving induction and exchanging the Jacquet functors for the
contravariant ones. For instance, the first map is the composite
$i b\simeq i a v\simeq A j v\simeq A V j^{op}\simeq B j^{op}$. All maps
are obtained by composition and whiskering, hence natural on all morphisms.
The construction makes no assertion about matching particular adjunction
units or counits. The existence statement is given without proof.

The source for the two parabolic comparisons is Bernstein, *Representations
of p-adic Groups*, notes by Rumelhart, §5.1, Theorem 31(4–5), p. 100
(`bernstein-rumelhart-1992-representations`). See also Cheng and Kaletha
(`cheng-kaletha-2607-10660-v1`), Proposition 2.5.3(2–3,6), p. 12. The
transport construction is a formal consequence of the indicated input maps.
