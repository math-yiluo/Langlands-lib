# Proof of continuity and support for stable regular evaluations

`realStableRegular` concerns the generators in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.4,
pp. 477–479, especially (2) and (3). It uses the individual normalized
integrals of `ArchIntegrals` for I.2.4, pp. 34–35, with the discriminant
downstairs and quotient measure upstairs. The order-zero estimate is a
direct argument on the support stages of `ArchTest`.

Let \(\pi\) be the projection of the auxiliary extension. If all auxiliary
tests vanish, the estimate holds with constant zero. Otherwise choose a
test \(g\) nonzero at \(z\). Right translation preserves the inverse central
character and translates a compact bound for support downstairs. For
any point \(x\) upstairs one may therefore use
\[
 h(y)=2g(yx^{-1}z)/g(z)
\]
as an auxiliary test whose absolute value exceeds one at \(x\).

`aux_cover` takes the images under \(\pi\) of the open sets where such a
test has norm greater than one inside the interior of a compact set.
The projection is open and surjective. Extract a finite subcover of
\(K\) downstairs and let \(L\) be the union of the associated compact sets
upstairs. If \(f(y)\ne0\) for a test in the stage of \(K\), one of these
sets supplies \(x\in L\) with \(\pi(x)=\pi(y)\) and \(|h_j(x)|>1\).
The points differ by a central element. The same inverse character
multiplies both \(f\) and \(h_j\), so
\[
 |f(y)|\le |h_j(y)|\sup_L |f|\le \left(\sum_k |h_k(y)|\right)\sup_L |f|.
\]
This argument works without a unitarity condition.

`aux_stage` integrates the finite majorant on the centralizer quotient
using `Y.k` and includes the absolute value of the normalizing factor
in the constant. `aux_continuous` uses the empty word of derivatives to
obtain continuity at zero on every stage. The finite sum is continuous,
and the two quotient topologies give continuity of the evaluations.

A test supported away from all the indicated orbits has zero integral
on each of them. This proves support of the stable evaluation and hence
membership over every specified semisimple locus containing the orbits.
Projection intertwines conjugation, so the pullback distribution has
support over the finitely many rational orbits of the projected
representatives, as required for `auxiliaryOver`.
