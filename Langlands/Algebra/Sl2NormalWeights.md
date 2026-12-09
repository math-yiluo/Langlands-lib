# Cartan weights on the cokernel of a raising operator

Over a field of characteristic zero, let \(A,B,H\) act on a vector space and
satisfy \([A,B]=H\) and \([H,A]=2A\). The module defines
`sl2NormalWeightPolynomial k n` as \(\prod_{j<n}(X+j)\). The operator
`sl2NormalCartan` is the action of \(H\) on the quotient by \(\operatorname{im}A\).
If \(A^n=0\), `aeval_sl2NormalCartan_eq_zero` proves that this action is
annihilated by the polynomial.

The proof uses the raising-power commutation in `JacobsonMorozov` and
\(HA^m=A^m(H+2m)\). If \(A^{m+1}x=0\), these identities put
\((H+m)x-(m+1)^{-1}ABx\) in \(\ker A^m\). The image of \(A\) is
\(H\)-stable, so induction in the kernel filtration sends the resulting
polynomial values into that image. The quotient map intertwines the
polynomial evaluations.

This is the linear algebra for the weights transverse to the adjoint orbit of
a nilpotent element in an \(\mathfrak{sl}_2\) triple. See Nolan R. Wallach,
*Real Reductive Groups I*, §8.3.7, for their role in the Euler action on
nilpotently supported distributions.
