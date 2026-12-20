# Genuine continuous vectors in the covering cutoff

For the right regular representation on the covering automorphic quotient,
write $S$ for the full discrete part and $G_\varepsilon$ for the space on
which the coefficient group acts through $\varepsilon$. The discrete space
`jointCoverBase` is $P=S\cap G_\varepsilon$. The submodule
`jointCoverContinuous` is $Q=S^\perp\cap G_\varepsilon$. This definition
comes from the orthogonal decomposition by `discretePart` and the coefficient
equations defining `kpGenuineL2`. It makes no assertion about an Eisenstein
parametrization.

The submodule $Q$ is closed by the continuity of translations and invariant
by centrality of the coefficient group and invariance of $S^\perp$.
For a genuine vector $y$, projection onto $S$ preserves genuineness because
`starProjection_map_comm` applies to all coefficient translations. This
projection therefore equals the projection onto $P$. The remaining vector
lies in $Q$ and its difference from $y$ is orthogonal to $Q$. Thus
`jointCoverContinuous_projection` identifies the projections onto $P^\perp$
and $Q$ on genuine vectors.

Let $J$ be convolution by an anti-genuine test on the quotient by the split
centre with respect to a left Haar measure. Translating the output by a
coefficient element $a$ passes through the integral by isometry. The change
of variable by left multiplication and the factor $\varepsilon(a)^{-1}$ of
the test then give the eigenvalue $\varepsilon(a)$ on the output.
`jointCoverIntegral_commutes` applies
`commutesWithInvariantProjections_integral` to representatives of the split
quotient. Combining the two facts with the projection identity gives
$J\operatorname{pr}_{P^\perp}=J\operatorname{pr}_Q$.

`CoverPeriodModel.cellRemainder_eq_continuous` multiplies this identity on
the left by an arbitrary bounded operator before taking the cell diagonal
and integrating over a cutoff. With a joint covering presentation and
anti-genuine empty-word test, `spectralAsymptotic_of_continuous` applies
`spectralAsymptotic_of_cells` after this substitution. The asymptotic for
the scaled genuine continuous integrals, with zero discrete contribution,
is a hypothesis of this last implication.
