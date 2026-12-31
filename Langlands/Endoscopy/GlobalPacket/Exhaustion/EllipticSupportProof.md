# Proof of elliptic support

First split an elliptic multiset sum. `Multiset.nodup_add` gives disjointness
and absence of repetitions on each side, and each individual block is still
fixed by duality. It follows that a sum of the form
\(s+\operatorname{dual}(s)+r\) with \(s\) of positive degree cannot be
elliptic. Pick a block of \(s\). Its dual equals that same block, contradicting
disjointness of the two summands.

For a proper product, `heckeBlocks` constructs a parameter with the prescribed
class and radius. Injectivity from `Rigid.injective` identifies it with the
given parameter, so the splitting argument applies. For a Levi source,
`heckeInduction` first gives a Levi block decomposition using lower-degree
support and exhaustion. Applying `heckeBlocks` and injectivity again yields
the impossible elliptic sum above.

Finally a member of a selected proper inducing part would give a Levi source
by `HeckeLevi.sources` and the inducing hypothesis. All these selections
are therefore empty, and `HeckeLevi.remainder_eq_zero` gives vanishing of
the regular proper trace sum.
