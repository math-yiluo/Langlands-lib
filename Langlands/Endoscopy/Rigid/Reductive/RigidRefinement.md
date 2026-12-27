# Compatible lifts in rigid cohomology

`ReductiveObject.exists_rigid_refinement` is a refinement lemma for the
z-extension approach to Theorem 4.11 of Kaletha, *Rigid inner forms of real
and p-adic groups*, Ann. of Math. **184** (2016). It uses the rigid
cohomology of §3.2. The argument adapts the construction with ordinary
Galois cocycles in [ZExtensionRefinementProof](../../LocalDuality/ZExtensionRefinementProof.md)
to rigid cocycles on $W$.

Suppose the base field has characteristic zero. Consider a morphism of valid
reductive objects $X\to Y$ with maps $f,b,g$ on the groups, their central
quotients and their specified central subgroups. Assume that the quotient
maps are fppf quotients by these subgroups. Take z-extensions $z:A\to\bar G_X$
and $t:B\to\bar G_Y$, with pullbacks $P_z$ and $P_t$ to the groups.
If classes on $P_z$ and $P_t$ have equal images in rigid cohomology for $Y$,
there is a z-extension over $\bar G_X$ with maps to both extensions over the
identity and $b$, respectively, and a rigid class on its pullback mapping
to the two given classes.

The extension used is $A\times_{\bar G_Y} B$ from
[LatticeRefinement](LatticeRefinement.md). The maps from its pullback give
the fibre product of $P_z$ and $P_t$ over $G_Y$. In `pullHom_isPullback`,
first cancel the defining square of $P_z$ from the defining square of the
new pullback. Paste the result with the square of the fibre product of
extensions, then cancel the square defining $P_t$.

Choose representatives. The two images differ by a conjugating point of
$G_Y$. Lift this point to $P_t$ using surjectivity on geometric points of
$t$. The operation `rigidConjugate` changes the second representative by
that lift. The orbit map is locally constant and the action of the band is
trivial, so centrality preserves the restriction and the class is unchanged.
The images now agree pointwise.

The universal property pairs the representatives into a cocycle. The
projections jointly detect the cocycle equation and local constancy.
For the algebraicity condition, [ReductiveLift](../ReductiveLift.md) gives
a homomorphism from a finite level into the central subgroup of $P_z$
realizing the restriction of the first representative. Compose it with the
central inclusion in the new pullback. Its second projection also gives the
required restriction because both maps land in the specified central subgroup
of $P_t$ and agree after projection to $G_Y$, where that subgroup embeds.
This produces the asserted rigid class with both prescribed images.
