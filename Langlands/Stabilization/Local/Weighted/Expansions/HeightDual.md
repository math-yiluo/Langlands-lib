# The vertical torus and its measure

MW III.2.6, p. 337 uses the torus of unitary unramified characters of $D(F)$ as the second coordinate of the dual. `HeightDualStatement` isolates the hypotheses on the height map. Its image is a full lattice $\Lambda$ in a real vector space and its kernel $K$ is compact and open. The theorem applies to any abelian topological group with these data.

The real dual modulo the periods of $\Lambda$ maps continuously and injectively into the Pontryagin dual by
$$
w(t)(y)=\exp(i\,t(h(y))).
$$
Here $t$ on the right denotes any representative of the parameter. Addition becomes multiplication and the image is exactly $L=K^\perp$. For Haar probability $du$ on the parameter torus and Haar measure $\nu$ on the dual the formula is
$$
\nu|_L=\nu(L)\,w_*du.
$$
With `IsDualHaar` for the primal measure $\mu$, the mass of $L$ is $\mu(K)^{-1}$. Thus the theorem gives the vertical measure condition in `TwistAxes.DualCoordinates` for this choice of parameters, with no choice of lifts of the nontrivial compact characters needed.
