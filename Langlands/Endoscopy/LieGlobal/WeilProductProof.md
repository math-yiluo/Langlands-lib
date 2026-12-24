# Proof of the product formula in diagonal coordinates

The theorem `weilProduct` proves [the diagonal product
formula](WeilProduct.md). For \(d\in k^\times\), multiplication by the
diagonal adele \(d\) preserves the diagonal field and has inverse
multiplication by \(d^{-1}\). Thus \(\psi^d(x)=\psi(dx)\) is again
continuous, nontrivial, unitary and trivial on \(k\). Multiplication
of an adele supported at \(v\) by \(d\) multiplies its \(v\)-component by
the image of \(d\). In particular `shifted` identifies the half-square
phase for \(\psi^d\) at \(v\) with \(t\mapsto\psi_v(dt^2/2)\).

Apply [finite-place factorization](PhaseFactorizationProof.md) to
\(\psi^d\). Its finite-adelic index is one by
[the scalar index calculation](FinitePhaseProof.md), using total
complexity and [compactness of the adelic quotient](../../Global/AdeleQuotientCompactProof.md).
This gives both the individual triviality off a finite set and the
product formula for any larger finite set, separately for each \(d_i\).

At each \(v\), distributing division by two over the sum and applying
additivity of the inclusion and character exhibits the diagonal phase
as the product of the scalar phases in separate variables. Each has
second degree. The local field structure on \(k_v\) gives compact open
exhaustion, so the [finite product rules](../../Theta/WeilIndex/Defs.md)
give second degree and the asserted factorization of the local index.
Take \(S\) to be the union of the finitely many exceptional sets.
Off \(S\) every factor is one. For any finite \(T\supseteq S\), commute
the products over \(T\) and the coordinates and use the scalar product
formula in each coordinate.
