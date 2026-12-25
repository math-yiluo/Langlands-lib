# Convergence via a continuous weight

`Langlands.Endoscopy.Tempered.weightedOrbitConvergence` proves
`WeightedOrbitConvergenceStatement` by constructing a measure to which
`orbitConvergence` (the proof of `OrbitConvergenceStatement`) applies.

Give $V$ its Borel structure and write $\mu_0$ for an additive Haar measure
on $V$. The measure $\mu=w\,d\mu_0$ is locally finite because $w$ is
continuous. Push it forward by the closed embedding $i$ and restrict to the
orbit $Gx$, giving
$$
\sigma=(i_*\mu)|_{Gx}.
$$
The orbit is Borel: $G$ is $\sigma$-compact, so $Gx$ is a countable union of
compact images of $g\mapsto g\cdot x$. The measure $\sigma$ is finite on
compact sets, since the preimage of a compact set under the closed embedding
$i$ is compact. It is nonzero: $\sigma(X)$ is the integral of $w$ over
$i^{-1}(Gx)$, and the set of $u$ with $w(u)>0$ and $i(u)\in Gx$ contains a
neighbourhood of the point given in the hypothesis, which has positive Haar
measure. By construction $\sigma$ is carried by $Gx$.

For $p\in P$ take the given automorphism $T$. Changing variables by $T^{-1}$
in a set integral, then using `map_inverse_linear` for the Haar factor and
the hypothesis $|\det_F T|_F\,w(Tz)=\Delta_P(p)\,w(z)$, gives
$$
(T^{-1})_*\mu=(w\circ T)\,d((T^{-1})_*\mu_0)
             = |\det_F T|_F\,(w\circ T)\,d\mu_0
             = \Delta_P(p)\,\mu .
$$
Since $p^{-1}\cdot i(z)=i(T^{-1}z)$, pushing $i_*\mu$ forward by
$y\mapsto p^{-1}\cdot y$ multiplies it by $\Delta_P(p)$. The orbit is stable
under $p^{-1}$, so the same identity holds for the restriction $\sigma$.
Applying `orbitConvergence` with the Borel structure on $P$ gives the
integrability of the orbit functions and the distribution for the specified
quotient measure.
