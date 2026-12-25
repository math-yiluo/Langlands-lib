# The orbit measure from a closed embedding

`linearOrbitConvergence` proves `LinearOrbitConvergenceStatement` by
constructing the measure required in `orbitConvergence`. The orbit $Gx$ is
Borel since the orbit map is continuous, $G$ is a countable union of compact
sets and $X$ is Hausdorff. For additive Haar measure $\mu$ on $V$, put
$$
\sigma=(i_*\mu)|_{Gx}.
$$
It is finite on compact sets since a closed embedding has compact preimages
of compact sets. The preimage of $Gx$ contains a neighborhood, so $\sigma$
is nonzero. The restriction gives the required almost-everywhere membership
in the orbit.

For each $p\in P$, its inverse acts on the image of $i$ through $T^{-1}$.
By `map_inverse_linear`, pushing $\mu$ forward by this inverse multiplies it
by $|\det T|_F=\Delta_P(p)$. Pushing forward by $i$ and restricting to the
invariant set $Gx$ gives the same multiplier for $\sigma$. Now
`orbitConvergence` gives absolute convergence and the distribution.

The auxiliary lemma `det_eq_of_sub_mem` simplifies the determinant
hypothesis when $V$ is a subspace of a finite-dimensional space and the
action on the quotient is trivial. The determinant factors as that of
the restriction times that of the quotient, whose factor equals one.
