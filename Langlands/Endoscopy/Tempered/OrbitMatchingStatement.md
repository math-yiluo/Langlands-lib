# Orbital matching under square dilation and a local chart

`Langlands.Endoscopy.Tempered.OrbitMatchingStatement` gives a local
criterion for the group matching clause of `Tempered.Transfers`.
It addresses the change of test functions involved in passing to regular
germs in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.3,
pp. 183–185, and D.4, pp. 188–189. The explicit criterion and its
normalization calculation are derived here.

## The geometric equations

`OrbitTerm` uses a point \(x\) in a space \(Y\) acted on by \(G\), a
complex weight, and a measure on \(G_x\backslash G\) compatible with the
given Haar measure on \(G\) and a two-sided Haar measure on \(G_x\).
Integrability on Schwartz–Bruhat tests is required. The unweighted
distribution integrates \(\phi(g^{-1}x)\), where \(g^{-1}x\) denotes
the action. `OrbitRow.value` is the sum of these distributions multiplied
by their weights. `LieMatches` asks for equality of the two rows at
each index. In the endoscopic application the rows describe the
transfer-factor sum and the stable sum of regular semisimple orbital
integrals, including discriminants.

A `GroupClass` for the term has a representative \(\gamma\) whose
centralizer is \(G_x\). Its integral uses the very same quotient measure
on the function \(g\mapsto f(g^{-1}\gamma g)\). `InChartAt` requires
that \(t^2(g^{-1}x)\) and \(g^{-1}\gamma g\) belong to the source and
target of the chart simultaneously and correspond whenever they do.
The group weight must be \(|t|^d\) times the Lie algebra weight. This
models the change in the square root of the absolute discriminant
under square dilation for regular orbit dimension \(d\).

`OrbitalNeighborhoods` requires fixed neighborhoods of the identities
where equality of these group sums suffices for the given group matching
relation. For each nonzero scale this includes all families of group
classes related to the two rows as above. In an application one must
verify that these equations detect group matching, including coverage
of the relevant orbits, the weights, the normalizations and any averages
in the matching relation.

## The conclusion

Suppose the ambient dimensions are \(d+r,d'+r\), respectively.
Use the same sequence \(t_n\) on both sides. On each fixed test the two
families of group tests must eventually be supported inside any prescribed
identity neighborhood and represent `regularDilation` in the indicated
charts. Then each pair satisfying `LieMatches` yields eventually matching
group tests. The two changes of scale both leave the factor
\(|t_n|^{-2r}\). Neither existence of matching Lie algebra tests nor
commutation with Fourier transform is asserted here.
