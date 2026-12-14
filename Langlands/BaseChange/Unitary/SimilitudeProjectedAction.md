# Smooth image of an outside operator

`ProjectedAction` expresses the local operator family obtained by holding outside tests fixed. The data are a strongly continuous isometric action $\pi$ on a complex Hilbert space, a bounded operator $T$ intertwining the action with its twist by $\theta$, and the identities
$$
 R(f)x=\int_G f(g)\pi(g)Tx\,d\mu(g).
$$
The inverse automorphism is continuous and each $R(f)$ has finite rank. These are hypotheses. The result is a local criterion for the normalized expansions in `SimilitudeProjectedTracePair`.

The algebraic subrepresentation `space` consists of smooth vectors in the image of $T$. It inherits the positive invariant form. The twisting relation shows that $T$ acts on this subrepresentation, since a vector fixed by $K$ maps to a vector fixed by $\theta(K)$. To prove admissibility, choose a compact open subgroup $K$ inside any open subgroup $U$. If $Tx$ is fixed by $U$, then $R(1_K)x=\mu(K)Tx$. Positivity of the mass puts all such vectors in a single finite-dimensional image.

For a left level-invariant test the image of $R(f)$ is fixed by that level, by left invariance of Haar measure. Moving $T$ outside the integral using $\theta^{-1}$ shows that the image lies in `space` without any closure assumption on the range of $T$. Pairing with arbitrary Hilbert vectors and using `Hecke.integratedAction_dual` identifies the restricted operator with the algebraic integrated action composed with `twistMap`. The Hilbert trace and the finite-rank trace are both computed on the same finite-dimensional fixed space by `operatorTrace_eq_trace_of_range` and `FiniteRankEnd.trace_eq_subspace`. This proves `ProjectedAction.operatorTrace_eq`.

`ProjectedAction.exists_model` compresses to the summand of `SimilitudeLevelSummand`. Applying the two character span inclusions of `SimilitudeUnitaryTrace` and then `exists_normalized_spectrum` proves `exists_projected_spectrum` with a common choice of terms and coefficients for all tests at the specified levels.
