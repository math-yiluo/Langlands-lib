# Compact squares and the positive Laplacian

For an adapted orthonormal basis $Y_i$ with signs $s_i$, the operator
`coverRayleighCompactCorrection` is the weighted sum
$B=\sum_i(1-s_i)d\pi(Y_i)^2$. The weights are zero on the noncompact
basis directions and two on the compact ones. Since the Rayleigh operators
are $i\,d\pi(Y_i)$, their sum of squares is the negative of `laplacian`.
The formula `laplacian_eq_lift_casimir_add` and the scalar action
`coverCompactFinite_center_scalar` therefore give $\Delta=cI-B$ for a
complex scalar $c$ equal to the negative Casimir scalar. Here the representation
is irreducible unitary and compact-admissible on a finite central cover in
inner type, with a minimal pair and Haar measures as in the scalar action result.

For any endomorphism $T$ commuting with the compact group,
`exists_coverRayleighLaplacian_stable` puts each compact-finite vector in a
finite-dimensional space stable under $T$ and $\Delta$, on which they commute.
Take the space from `exists_coverCompactFinite_block`. For each term of $B$
with nonzero weight, twice applying `coverCompactFiniteLieAction_graph` gives
stability and commutation. The formula for $\Delta$ finishes the proof.
