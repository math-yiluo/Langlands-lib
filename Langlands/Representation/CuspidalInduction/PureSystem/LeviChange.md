# Constituents across two depths on one plane

Use [Lower](Planes.md) to compare an old model $F$ and a new one $E$ on
the same plane. Write $H\le L$ for their Levis. The points $y$ of the
old model and $x$ of the new one may differ, with $K(y,b)\le K(x,s)$.

* `Lower.constituent` uses [`Blocks.constituent`](../Contact.lean#L28)
to take a simple constituent of the restriction of a simple $L$-object
$N$ to $H$. Injectivity on a nonzero vector witnesses `Appears`.
* `Lower.appears` works for every simple constituent $Y$ of this
restriction, even for general $N$. A nonzero intertwiner out of $Y$ is
injective. The inclusions of the two corresponding radical intersections
follow from the inclusion of local groups and equality of radicals.
Apply [`Blocks.factors_le`](../Contact.lean#L46) and then
[`Blocks.change_depth`](../DepthLink.lean#L33) using `resIndIso` for
the new induced object. This gives a nonzero vector in the block of the
object induced from $Y$ at $y$, inside the restriction of the object
induced from $N$ at $x$. By [`Blocks.least`](../Blocks.lean#L21) at least
one of the maps defining the block is nonzero.
* `Lower.enters` takes $N$ simple, $x$ incident to the grade-$n$ cell of
$y$, and an offered model there with the same radicals as $F$. If the
object induced from $Y$ is selected at $y$, the preceding map witnesses
survival. The label $N$ witnesses purity by `pureAlong_iff`. These are
the two conditions of [the classwise criterion](Criterion.md).
