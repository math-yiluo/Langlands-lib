# Closed points on the descended diagonal curve

Let \(P\) be a diagonal pencil of positive exponent \(n\) over a finite
field \(k\) with splitting field \(K\). For either side \(s\), write
\(A=P.\mathrm{rationalPatch}(s)\) for the descended chart ring.
`isDedekindDomain` equips \(A\) with the structure of a Dedekind domain.

First, `isDomain_over` proves that \(L\otimes_k A\) is a domain for an
algebraically closed extension \(L/k\) in the same universe. Indeed
`DiagonalGeometry` gives smoothness and connectedness after this base
change. The spectrum is locally Noetherian and its stalks are domains by
smoothness. It is therefore integral by
`connectedLocallyNoetherianDomainStalksIntegral`.

Taking \(L\) to be an algebraic closure, the injection
\(A\hookrightarrow L\otimes_k A\) gives the domain property over \(k\).
Integral closedness follows from smoothness over the field using
`DvrAffineReducedFibre.isIntegrallyClosed_of_smooth_over_field`.
The finite projection `finite_project` makes \(A\) a finite algebra
over \(k[t]\), so \(A\) is Noetherian of dimension at most one.

For a split point \(o\) above zero, `FibrePoint.place` is the kernel of
evaluation on \(A\). This prime contains the parameter \(t\), which is
nonzero by `injective_project`. Hence the prime is maximal.
For a free orbit, `Free.residueEquiv` identifies \(A/\ker(o)\) with
\(K\) as a \(k\)-algebra by the surjectivity proved in `DiagonalResidue`.
