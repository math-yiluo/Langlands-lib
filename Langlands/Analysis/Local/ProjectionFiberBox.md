# Fiber masses for boxes with translated slices

`FiberBox` is a geometric sufficient condition for the test in
`ProjectionFiberTest`. Take homomorphisms $K\xrightarrow{i}C\xrightarrow{p}G$
with image of $i$ equal to the kernel of $p$. A measurable set $s$ maps into
a measurable set $t$. For each $y\in t$ one can choose a lift $z$ for which
$i(k)z\in s$ holds exactly when $k\in W$, for a fixed set $W\subset K$.

Any other lift is $x=i(a)z$, so $i(k)x$ belongs to $s$ precisely for
$ka\in W$. A right invariant measure on $K$ gives this slice the mass of
$W$. Outside $t$ the slice is empty. `FiberBox.mass` proves this calculation
and `FiberBox.fiberTest` restricts it to an inverse-image subgroup.

For measurable $i$ and measurable multiplication, apply an ambient integration
formula with measurable fiber averages to the indicator of $s$. The average
is the mass of $W$ times the indicator of $t$, including at points off the
image. This proves `FiberBox.measure_eq` without a measurability condition
on the choice of lifts.
