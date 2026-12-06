# Local fiber integrals in the adelic block-swap formula

`blockSwapLocalFiber` varies one finite component of an adelic rectangular
matrix by addition. Suppose \(f\) is integrable on the adelic matrix space,
and write \(U_A\) for the matrices integral outside a finite set \(A\).
At a place \(v\notin A\), suppose that for almost every \(Z\in U_A\)
the fiber \(X\mapsto f(X_v+Z)\) is integrable, is invariant under integral
matrix translations, and has integral \(c_v f(Z)\) for additive Haar
giving the integral matrices volume one. Then the integral over
\(U_{A\cup\{v\}}\) is \(c_v\) times the integral over \(U_A\).

The proof partitions \(U_{A\cup\{v\}}\) into translates of \(U_A\) by the
local additive cosets. The sum of the integrals of the norm over these
translates is finite by integrability of \(f\). This allows the coset sum to
pass inside the integral over \(U_A\), where the volume-one local formula
identifies it with the assumed fiber integral.

For the adelic block-swap intertwining integral,
`intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul_of_fiberIntegrals`
uses the rectangular matrix coordinates and exhausts the adelic matrix
space by the regions \(U_A\). On a right half-plane the product of the
one-place constants \(L_v(s)/L_v(s+1)\) gives the partial pair factor
in the normalization of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1, pp. 606–607.
