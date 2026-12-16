# Linearizing the norm near the line and hyperbolic vectors

`FrameAxis.first` selects the line vector $(1,0,0)$ with level $a$ and
`FrameAxis.middle` the hyperbolic vector $(0,1,0)$ with level zero. For a
symmetric unit $a$, write $P_a$ for `framePair` and $Q(x)=P_{a^{-1}}(x,x)$.
The weighted displacement $L_a(i,j,k)=(a^{-1}i,j,k)$ maps the cube $I^3$
to the lattice specified in `HermitianFrameCongruence`.

The formula `norm_displaced` follows by expanding the pairing at the
selected vector $v$. With $t=i$ for the first axis and $t=k$ for the
middle axis, the norm of $v+L_a x$ equals

$$P_a(v,v)+σ(t)+t+Q(x).$$

These are the coordinates in which the linear term has no dependence on
$a$. To remove the quadratic term on a chosen scalar summand, take an
idempotent $e$ and a scalar $c$ with $c+c=1$. Let $x'$ be $x$ with
$cQ(ex)$ added in the coordinate $t$, and let $t'$ be that new coordinate.
`complement_correction` shows that $(1-e)x'=(1-e)x$.
`norm_corrected` rewrites the same norm as

$$P_a(v,v)+σ(t')+t'+Q((1-e)x').$$

Indeed $Q(ex)=eQ(x)$ by bilinearity and idempotence. It is symmetric by
`framePair_swap`, so the new linear term contains exactly $eQ(x)$.
This identity is algebraic and requires no size condition on the displacement.
