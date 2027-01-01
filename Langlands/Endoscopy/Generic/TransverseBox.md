# Compact neighborhoods and transport of moving fibers

`Transverse.boxes` uses the ordinary and twisted product formulas of
`Transverse.coordinates`. Write $b=\theta\circ\operatorname{Int}(s)$ and
$Q=sq$. If $k$ is fixed by $b$ and acts compatibly with the two axes of the
ordinary chart via $a,g$, twisted conjugation by $sks^{-1}$ sends $Q(x,y)$
to $Q(ax,gy)$ wherever the axis formulas hold. This follows by multiplying
out the twisted product. With an additional moving factor $d(x,0)$ on the
left of $k$, the action takes $Q(0,y)$ to $Q(x,gy)$.

Choose closed balls of the same positive radius so that their product lies
in both density neighborhoods, the product formulas hold there, and the
ordinary product image is an open subgroup inside the prescribed identity
neighborhood. This uses `Transverse.subgroup` and `Transverse.measures`.
Shrink the radius simultaneously so that $k=d(0,v)$ acts by maps of norm at
most one for each $v$ in the second ball. These maps preserve both balls.
For $p=r(x,v)$ the two continuous maps in `CompactTwistedBox` are projection
to $x$ in inverse coordinates and replacement of $p$ by $r(0,v)$. The two
identities above give the required common translated second coordinate.

For any compatible action with $\det(a)^2=1$, use $A=U\cap a^{-1}U$ and
$A'=aA$. Both are compact open neighborhoods of zero. The determinant
condition makes the Haar scaling character one, so they have equal measure.
The first identity then proves `TransportsFibers` on every subset of the
second ball that $g$ carries into that ball.
