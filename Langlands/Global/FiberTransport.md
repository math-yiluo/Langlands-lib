# Transport of continuous fiber measures

Suppose a continuous map $q$ from a locally compact second countable Hausdorff space has a continuous disintegration with fiber measures finite on compact sets. Assume that the base is Hausdorff and its measure is finite on compact sets and positive on nonempty open sets. If a homeomorphism $T$ preserves $q$ and pushes the source measure to $c$ times itself, then `HasContinuousFiberDensity.map_fiber` shows that $T$ pushes each fiber measure to $c$ times itself.

For a real compactly supported continuous test, `realDensity` integrates it along the fibers. Its support lies in the compact image of the test support by concentration on levels. Testing against real weights gives `IsRealTestDensity` by embedding the integrals into the complex numbers. Changing variables in the source integral for the test composed with $T$ gives a second density. `IsRealTestDensity.unique` equates the densities everywhere. Equality on compactly supported continuous tests then identifies the two regular measures on each level.

For additive Haar measure, uniqueness up to scale supplies the multiplier of any continuous additive automorphism preserving $q$. Applying the measure identity to neighborhoods proves `HasContinuousFiberDensity.mem_support`.
