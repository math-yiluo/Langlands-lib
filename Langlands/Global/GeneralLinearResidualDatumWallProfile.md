# Ordered real profiles at a single residue

Let the real slots of a height interval chart at zero be $1/2$ at $j$, $-1/2$ at $h>j$, and zero elsewhere. `IsInteriorWallEnd j h k p` chooses the left end $k=j$ with $p=1$ when some index precedes it, or the right end $k=h$ with $p=-1$ when some index follows it.

`IsInteriorWallEnd.profile` constructs a centre whose real slots $x_i$ are weakly decreasing and satisfy
$$
p x_k\le 0, \qquad p(x_k-x_i)\le 1 \quad\text{for every }i.
$$
These are the exponent bounds for translating the first argument alone and both arguments together in a Weyl height test. The construction uses the slot formula in `HeightIntervalChart.realSlots` and the weighted projection `centreOfHeights`.

A slot with zero offset is alone in its interval. In fact, any distinct position in that interval would differ by a nonzero integer, which none of the prescribed offsets permits. Thus every adjustment constant on the two marked positions is constant on each interval. Let $W$ be the sum of the positive integral centre weights and put $M=2W+1$. For the left end, raise all slots before $j$ by $M$ and lower all slots after $h$ by $1/2$. For the right end, lower those after $h$ by $M$ and raise those before $j$ by $1/2$. The adjusted slots have the required order and signed gaps. Each signed adjustment is at least $-1$, and at least one is $M$, so the signed weighted mean of adjustments is at least one. Subtracting the mean gives the asserted sign without changing gaps.
