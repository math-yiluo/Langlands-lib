# The unit orbits of the connected centralizer

This module identifies the orbits of the two axes in the coordinates of `ImaginaryWallFixed`. The exponentials of $T$ and $U$ lie in the connected centralizer because each generator is a fixed bracket and the entire one-parameter subgroup centralizes the wall element. The adjoint differential equation gives rotation of $V$ toward $U$ by the first exponential and a hyperbolic rotation of $T,V$ by the second.

The elliptic orbit stays on the positive sheet. Otherwise continuity and connectedness would produce a zero axial coordinate at level one. For a point $(x,z)$ there, choose boost parameter $\operatorname{arsinh}|z|$. On the split level $-1$, choose $\operatorname{arsinh}x$ instead. In both cases rotation by $\arg z$ then reaches the point. The descriptions `rankOneOrbit_elliptic` and `rankOneOrbit_split` identify these sets with the two model unit orbits.
