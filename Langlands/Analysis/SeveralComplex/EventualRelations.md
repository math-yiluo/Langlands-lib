# Uniform eventual relations for holomorphic tuples

Let $z_n$ converge to $p$ in an open subset $U$ of $\mathbb C^d$ and let
$c_n$ be arbitrary linear forms on $\mathbb C^I$ for a finite set $I$.
`uniform_eventual_relations` gives an index $N$ such that every holomorphic
tuple $f$ on $U$ satisfying $c_n(f(z_n))=0$ eventually satisfies these
equations for every $n\ge N$. The common domain matters. There is no
assumption on how the forms vary with $n$.

In particular there cannot be tuples $f_j$ on this domain with
$c_j(f_j(z_j))\ne0$ and $c_n(f_j(z_n))=0$ for every $n>j$. Taking $j=N$
would give a contradiction. This consequence is useful for testing
orthogonality in a family with finitely many holomorphic generators.

## Proof and origin

This is a deduction from the closedness of linear relations on convergent
power series and the Baire category theorem. For $x_n=z_n-p$, the module
`eventualRelations` consists of tuples of convergent series at zero that
satisfy the relations upon evaluation at $x_n$ for all sufficiently large
$n$. Addition and multiplication commute with evaluation near zero. Only
finitely many coordinates need a common neighborhood at each use of these
identities.

Pass to the quotient by this module and take the Taylor tuple of $f$ at $p$.
Its image in the quotient vanishes exactly when the original relations hold
eventually, by `eval_analyticTaylor`. This condition is closed in the
compact-open topology by `isClosed_linearRelation_of_continuous_coeff`
applied to the quotient map and `continuous_holomorphicTaylorCoeff`.

The space of holomorphic tuples is complete for uniform convergence on
compact sets by `isClosed_holomorphicFunctions`. Its closed subspace of
eventual solutions is therefore a complete metrizable topological vector
space. The solutions on each fixed tail form a closed subspace, and these
subspaces cover the eventual solutions. By Baire one of them has nonempty
relative interior and hence equals the whole space of eventual solutions.
