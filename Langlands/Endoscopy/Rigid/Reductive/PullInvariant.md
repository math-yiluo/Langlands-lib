# The rigid invariant from a pullback

Let $X=[Z\to G]$ be valid in characteristic zero, with $K$ an algebraically
closed separable closure. Fix a canonical extension $u\to W$ and a Kaletha
torus family $i$. To compute the invariant of an ordinary rigid class, use
`lift_pull` to lift it to $P=G\times_{\bar G} H$, for some z-extension
$H\to\bar G$ of the quotient. The distinguished subgroup of $P$ is $Z$,
and its quotient is $H$. Since the derived subgroup of $H$ is simply
connected, this pair admits a cocenter model `pullCocenter`.

`pullRigid` projects rigid classes back to $X$. For a class on the pullback,
`pullValue` first reads its invariant through the chosen cocenter and then
uses `pullMap` to project the lattice class to $X$. The definition
`rigidInvariant` chooses one lift and returns this value. This construction
uses the projection identities that determine a reductive family in the
uniqueness argument.

For a morphism of reductive objects and compatible z-extensions,
`pullValue_map` follows from `Cocenter.invariant_natural` on the induced
morphism of pullbacks and the commuting square on augmentation quotients.
For two arbitrary lifts of classes related by the morphism,
`exists_rigid_refinement` supplies a single class mapping to both lifts.
Applying the computation to its two projections gives `pullValue_natural`.
For an identity morphism this proves independence of the lift, expressed
by `rigidInvariant_pull`. Applying the same formula to chosen lifts proves
`rigidInvariant_natural` for every morphism. Finally, when $X$ already has
a cocenter model, apply cocenter naturality to the projection $P\to G$.
This proves `rigidInvariant_of_cocenter`, identifying the construction with
the direct computation for any such model.
