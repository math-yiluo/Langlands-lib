# Applying the matrix modulus to the two split families

`splitNilpotent` proves `SplitNilpotentStatement` for the pinned models
of $\operatorname{SO}_{2n+1}$ and $\operatorname{Sp}_{2n}$.
In both families `SplitBC.coe_gramUnit` identifies the Gram matrix $J$
with the underlying matrix of a unit.

`split_gram_transpose` checks the sign of the transpose entry by entry.
It extends the calculation over $\mathbb C$ in
`Langlands.Endoscopy.Classical.SplitBCDualProof` to any field.
In type B the antidiagonal entries are all $1$,
so $J^t=J$. In type C reversal interchanges the first and last $n$ indices
and changes the sign on the antidiagonal, giving $J^t=-J$. In both cases
entries off the antidiagonal vanish.

`SplitBC.points` imposes the isometry equation, with the additional
determinant-one condition in type B. It therefore includes every isometry
of determinant one. The condition $y^tJ+Jy=0$ and the conjugation formula
hold by definition for `SplitBC.lieSpace` and `SplitBC.adjointAction`.
Applying `matrixModulus` gives `OrbitModulus` for every nilpotent $x$ in
this Lie algebra, with exponent the rank of $y\mapsto xy-yx$ on it.
