# Frames on the covering scheme

Let $p:Z\to X$ be a map over $B$ and suppose that $J$ represents the units on $Z$
over $X$. Write $X_T=T\times_B X$ and $Z_T=T\times_B Z$. For $V$ over $X$
and $a:V\to X_T$ over $X$, the map `leg p a` is the induced map
$\ell_a:V\times_X Z\to Z_T$. The pullback square `unitFamilySquare` gives
`leg_square` by cancellation of pullback squares. Thus `change` identifies
$V\times_X Z$ with $V\times_{X_T} Z_T$. The lemmas `change_natural` and
`scalar_change` compare restriction and the action of the units on these two
models of the test scheme. For the latter, the comparison followed by the test
isomorphism for Weil restriction and the map forgetting the parameter is the
identity, as can be checked on both projections.

For a line bundle $L$ on $Z_T$, `Frame p L a` is the type of arrows in the Picard
groupoid from the pullback of $\mathcal O_Z$ to $\ell_a^*L$. This source depends
only on $V$ over $X$. A `Framing` for $L$ and a torsor $P$ on $X_T$ identifies
points of $P$ over each $a$ with these frames, compatibly with restriction in $V$
and scalar multiplication by $J(V)$.

`realize` composes the frame torsor equivalence for line bundles with the
restriction of multiplicative torsors along the map $Z_T\to X_T$, then applies
the morphism universe lift used in the classifying groupoid. The two equivalences
are inputs of types `GmFrameEquivalence` and `UnitTorsorEquivalence` for this
parameter. Their point formulas and `change` first give frames from
$\ell_a^*\mathcal O_{Z_T}$. The arrow `origin` identifies the chosen source
with this one by pulling back the trivialization on $Z_T$. Its naturality follows
from `pullHom_pullHom`. The lemma `GmFrame.unitHomEquiv_comm` allows scalars to
pass through this identification. This gives `canonical`, and `canonical_map`
records that a line bundle arrow acts on the resulting frames by postcomposition.
