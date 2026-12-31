# Roots on a fixed apartment

`FixedApartmentRootsStatement` gives a Euclidean version of folding for the
relative roots in twisted descent. Let $R$ be a finite crystallographic root
set, possibly nonreduced and possibly spanning only a proper subspace of $E$.
Suppose a linear isometry $σ$ of $E$ onto itself preserves $R$, and identify
$B$ isometrically with the fixed subspace via $i$. Write $p$ for the adjoint
of $i$. If $pα$ is nonzero for every $α$ in $R$, then $p(R)$ is again a root
set in the sense of `GMFamily.IsRootSet`.

This is an internal linear algebra lemma for the passage from relative roots
to a twist preserving a chamber. A regular fixed vector ensures the nonvanishing
condition. The formulation uses the fiber argument of
`Langlands.Endoscopy.Weighted.RelativeRootFibers` and
`Langlands.Endoscopy.Weighted.RelativeRootReflections` at the level of Euclidean
root vectors, so it applies directly to `GMFamily.IsRootSet` without a choice
of based root datum.
