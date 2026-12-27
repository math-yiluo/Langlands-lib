# Integral toral coordinates for Levi heights

Let \(C\) be a `LocalLevi` for an unramified quotient \(\pi\) of the
absolute Galois group of \(F\). Write \(M\) for the Levi, \(T\) for
its pinning torus and \(X,Y\) for the geometric character and cocharacter
lattices in the chosen coordinates. For every \(m\in M(F)\),
`LocalLevi.exists_cocharacter_valuationHeight` gives a single \(y\in Y\)
such that for every rational character \(\chi\) of \(M\),

\[
  \langle \chi|_T,y\rangle=-\operatorname{ord}_F(\chi(m))
\]

after casting to \(\mathbb R\). The sign agrees with `valuationHeight`.
This is a derived integrality result for the Iwasawa heights used in
lattice truncation.

## From Levi points to torus points

Take the kernel of the homomorphism recording all rational character
valuations. For each rational cocharacter its dynamic unipotent subgroup
lies in this kernel on rational points, since all rational characters
restrict trivially there. The pinning supplies a regular rational
cocharacter. Applying `Dynamic.exists_centralizer_mul_inv_mem` with
rational point density for the reductive group over the infinite field
\(F\) gives a centralizer representative modulo this kernel.
`centralizer_le_range` places it in the image of \(T(F)\). Thus
`exists_torus_valuation` gives \(t\in T(F)\) with the same simultaneous
valuations as \(m\).

## Evaluation in an unramified field

`torusValue` evaluates a geometric weight on the extension of \(t\)
to the separable closure. This sends addition to multiplication.
The pinning action on weights factors through \(\pi\), so equivariance
of evaluation fixes each value under \(\ker\pi\). Choose a finite
unramified stage \(Q\) containing its fixed field. `stageValue` regards
the same unit in \(Q.K\), and `torusOrder` takes its negative integer
order, giving a linear map \(X\to\mathbb Z\).

On \(\chi|_T\), compatibility of character evaluation with base change
and restriction identifies the value with the scalar extension of
\(\chi(t)\), where the inclusion of \(T\) in \(M\) is understood.
The stage preserves normalized orders, proving `torusOrder_restrict`.
Finally the perfect pairing identifies the integer functional on the
whole lattice \(X\) with a cocharacter. The equality of the simultaneous
valuations of \(t\) and \(m\) gives the asserted formula.
