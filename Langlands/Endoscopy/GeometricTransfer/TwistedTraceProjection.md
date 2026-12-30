# Invariant representatives of matrix coefficients

This is an algebraic step toward constructing parameters for the
semisimple supports of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.5.1–2, pp. 119–122. It concerns matrix
coefficients on a union of twisted orbits.

Work over an algebraically closed field of characteristic zero. Let
\(G\) be connected reductive, \(\alpha\) an automorphism and \(\rho\)
a matrix representation. Suppose \(X\) is closed under twisted conjugation
and \(x\mapsto\operatorname{tr}(\rho(x)Q)\) is invariant on \(X\).
`exists_intertwiner` finds \(A\) with
\(A\rho(g)=\rho(\alpha(g))A\) for every rational point \(g\) and
\(\operatorname{tr}(\rho(x)A)=\operatorname{tr}(\rho(x)Q)\) on \(X\).

The tensor representation `operatorRep` acts on vectorized matrices by
\[
  A\longmapsto \rho(\alpha(g)) A \rho(g^{-1}).
\]
Cyclic permutation in the trace converts this action into twisted
conjugation of the argument. Thus `vanish`, the kernel of evaluation on
\(X\), is stable. Stability on rational points suffices because the group
is smooth over an algebraically closed field. The characteristic-zero
semisimplicity theorem for reductive groups supplies a stable complement.
Take the component of \(Q\) in that complement. It has the same values
on \(X\), so the difference from each of its translates lies both in the
kernel and in the complement. It is therefore fixed, which is exactly
the required intertwining equation.

For an indexed family of representatives, `exists_trace_on` takes the
union of their orbits as \(X\). A single coefficient taking the prescribed
value along each orbit then gives a `TwistedTrace` with the prescribed
values at the representatives.
