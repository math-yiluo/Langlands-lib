# Translation of packet spans from compact averages of translates

Let \(K_\infty\) be the standard maximal compact subgroup of
\(\mathrm{GL}_{r+1}(F_\infty)\), with its normalized Haar measure
\(d\kappa\), embedded in \(\mathrm{GL}_{r+1}(\mathbb A_F)\) at the
archimedean places. Write \(R\) for the right regular representation on
canonical \(L^2([\mathrm{GL}_{r+1}])\). A weight is a continuous function
\(w\) on \(K_\infty\) whose left translates span a finite-dimensional space
(`finiteWeights`). Its average of a vector \(x\) is
\[
  A_w x=\int_{K_\infty} w(\kappa)\,R(\kappa)x\,d\kappa .
\]

`GeneralLinearCuspidalDatumAveragedPacketTranslationStatement` fixes a
block shape of \(\mathrm{GL}_{r+1}\). It asserts that \(A_w R(a)u\) lies in
the closed span `cuspidalDatumShapePacketSpan` for every adelic point
\(a\), every generating packet class \(u\) of the shape and every weight
\(w\).

`mem_closure_compactFiniteAverages` shows that every vector \(x\) of
canonical \(L^2\) lies in the closure of its averages \(A_w x\). The orbit
\(\kappa\mapsto R(\kappa)x\) is continuous. A continuous normalized bump
supported where \(\|R(\kappa)x-x\|<\varepsilon/2\) gives an average within
\(\varepsilon/2\) of \(x\). Weights are uniformly dense in the continuous
functions on \(K_\infty\), because the coordinate representation of
\(K_\infty\) is faithful. The representation is unitary, so a weight
uniformly within \(\delta\) of the bump changes the average by at most
\(\delta\|x\|\).

`generalLinearCuspidalDatumPacketTranslation_of_averaged` derives
`GeneralLinearCuspidalDatumPacketTranslationStatement` from the averaged
statement. The closed span contains all averages of \(R(a)u\), so it
contains their closure, and hence \(R(a)u\) itself.

The approximation is the standard approximate identity argument on a
compact group. The same argument appears in the density of compact-finite
vectors in `Langlands.Global.AdelicL2FiniteVectorDensity`.
