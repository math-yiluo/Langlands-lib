# Translation on relative frames

The twisting operation in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.15, p. 84, has to be compared with translation of stabilizer
torsors on the regular open. This module derives the comparison on frames
from identities on representatives, over a general base.

Fix a reference pair $P$ with a `RegularAction` of $H$, an $H$-torsor $R$,
and pairs $Q,Y$. `DiscProduct.FrameTranslation` asks for a natural rule
$[r,q]$ sending points of $R$ and of the bundle of $Q$ to points of the
bundle of $Y$. It is equivariant for $G$ on the second input and preserves
the field. For $p$ with the same field as $q$, if $gp=h p$ under the
respective actions of $G$ and $H$, the diagonal identity is
$[hr,gq]=[r,q]$.

For a frame $s$ from $P$ to $Q$, `pair` represents the frame
$p\mapsto[r,s(p)]$. It intertwines translation on $s$ by precomposition.
To check translation on $r$, choose $g$ carrying $h^{-1}p$ to $p$ and
apply the diagonal identity to the matching points $h^{-1}p$ and
$s(h^{-1}p)$. When $H$ is commutative, the contracted product universal
property now gives `tensorMap` from the tensor product of $R$ with the
frames of $Q$ to the frames of $Y$. This is an isomorphism in the torsor
groupoid. Naturality follows by evaluating both maps on representatives.

For affine commutative $H$ and a family of such rules compatible with
arrows, `NaturalTranslation.comparison` packages the identification as a
natural isomorphism using the chosen tensor products of `TorsorTranslation`.
