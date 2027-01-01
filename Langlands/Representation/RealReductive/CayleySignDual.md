# The annihilator of the compact Cartan signs

Let $F$ be a relative family of $n$ real roots, with compact Cartan sign
space $B\subseteq\mathbf F_2^n$. Define `signDual` to be its annihilator
$B^\circ$ in the linear dual. Equivalently, by `mem_signDual_iff`, a linear
form belongs to this subspace exactly when it vanishes on the sign vector
of every point of the compact part of the initial Cartan.

The coordinate test `singleFlip_iff` is duality applied to `mem_signSpace_iff`.
The flip of $i$ alone is realized precisely when every form in $B^\circ$
vanishes on the $i$th coordinate vector. The usual dimension formula for
an annihilator, combined with the cardinality of a finite vector space,
gives $|B^\circ||B|=2^n$. Both factors are positive, so for a natural number
$d$ the bound $d\le |B^\circ|$ is equivalent to
$(d-1)|B|<2^n$ with natural subtraction.

`hasCayleyDecomposition_of_supported_signDual` applies these facts to
imaginary induction of irreducible discrete series on full real points.
Assume the relative parity eigenvalues occur, the compact vector is a
series vector for the inducing representation, and the parameter vanishes
on every selected coroot. Suppose each coordinate vector is detected by
some form in $B^\circ$ and that the complex dimension of the commutant is
at most $|B^\circ|$. For a nonempty family choose a coroot coarsening by
`exists_corootCoarsening`. The coordinate test excludes every single flip
and the dimension bound gives the strict inequality of
`hasCayleyDecomposition_of_compactSigns`, yielding the transformed Hilbert
decomposition. For an empty family $|B^\circ|=1$, so
`hasCayleyDecomposition_of_commutant_le_one` applies to the original datum.
