# The two Haar volume formulas for restriction

`MeasuredFibreStatement` derives the restriction maps of
Mœglin–Waldspurger, volume I, III.2.4, pp. 326–327, in a chosen
rational chart under explicit regularity and measure hypotheses.

`MeasuredFibre X H D` records the group scheme inclusion $i$, torus
quotient $q$, rational point $d$ and chart $j$ of III.2.3. The closed
subgroup is the kernel of the fppf quotient. The chart is the fibre at
$d$, with the two-sided action identity, and $d$ generates the quotient
of $D(F)$ by the image of the rational centre. The target is untwisted.
The source and target have `StableSource` data, which include coherent
orbital measures and trivial characters. The ground field is
non-archimedean local of characteristic zero.

The chart is assumed to carry strongly regular points to strongly
regular points. The chosen Haar measure $dD$ on $D(F)$ normalizes the
ambient and full stabilizer Haar measures. For one compact open
subgroup $K$ of $H(F)$ the required formula is
$$
dh(K)=dg(i^{-1}K)\,dD(qK).
$$
The analogous formula holds on one compact open subgroup of the
full stabilizer for each regular point. The ambient measure $dh$ is
also right invariant.

The first conclusion constructs `CompactInclusion` on rational points,
including common integration factors and the square root discriminant
comparison. Under equality of the rational component indices, the second
conclusion gives restriction $f\mapsto f\circ j$, equality on ordinary
and stable rows, descent to stable quotients and pushforward of geometric
and stable geometric distributions. The component indices account for
the change from full to neutral stabilizers in the orbital forms.
