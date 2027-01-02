# Reflections in the stabilizer of the test vectors

Let $T$ be a series Cartan for a parabolic pair $S$ and a Hilbert
coefficient. Take split directions $U$ and suppose the roots vanishing on
`T.testVectors U` satisfy `HasEvenRealPairingsOn`. In a group of inner type,
let $g$ normalize the Cartan and fix the test vectors pointwise. Write $X$
for the parabolic regular element viewed in the Cartan. `reversedRoots`
selects the numbered positive vanishing roots $\alpha_i$ with
$\operatorname{Re}\alpha_i(\operatorname{Ad}(g)X)<0$.

`actsByCorootReflections_of_fixed` proves that the Cartan action of $g$
is the product of the reflections indexed by this set. It fixes the common
kernel and negates precisely the corresponding coroots. This describes the
action, without specifying a lift in the group.

## Proof

For a relative family, an element acting by coroot reflections preserves
the Cartan, as seen on the common kernel and coroots using the expansion in
`CayleySignImage`. The same expansion shows that each real root evaluation
changes sign exactly when its index is selected. Indeed the other coroots
are in its kernel by `CayleySignRotation`.

Pulling a vanishing root back along $g$ gives a root by `CartanRootTransport`.
It still vanishes on the test vectors, hence is real by hypothesis. Its
split restriction is a parabolic root, so its value on $X$ has nonzero
real part. Use `CayleyReflectionCount` to realize the reflections selected
by `reversedRoots` by a compact normalizer $w$. The product $wg$ fixes the
test vectors, and the positive vanishing roots have positive real parts on
both $X$ and $\operatorname{Ad}(wg)X$. Every vanishing root is one of these
or its negative by `CayleyVanishingFamily`. The chamber criterion of
`CayleyVanishingChamber` gives trivial action of $wg$ on the Cartan. Since
$w$ acts by signs on the coroots and fixes the kernel, its inverse acts the
same way, proving the claim.
