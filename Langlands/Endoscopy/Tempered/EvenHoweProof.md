# Local Fourier bounds in even special orthogonal type

The module proves `Langlands.Endoscopy.EvenOrthogonal.evenHowe`, which
is the statement `EvenHoweStatement`. The proof specializes three
results about subgroups of matrix units to the determinant-one isometries
`evenPoints m d`, acting by conjugation on their Lie algebra
`lieSpace m d`. The required contraction property comes from
`evenNilContraction`.

1. The field \(F\) is given the norm `LocalGalois.localNormedField F`,
   which is ultrametric and complete. The Lie algebra carries the linear
   adjoint action `evenLinearAdjoint m d`.
2. `evenNilContraction`, the proof of `EvenNilContractionStatement`,
   gives a compact open additive subgroup \(L\) of the Lie algebra with
   the following property. Let \(p\in F^\times\) with \(p^h\to 0\) and let
   \(x\in L\) be nilpotent. Then some group element \(g\) satisfies
   \(p^{-1}(g\cdot x)\in L\). Moreover, for every \(s\in L\), the element
   \(g^{-1}\cdot s\) is congruent modulo \(L\) to a commutator
   \(yx-xy\).
3. `Langlands.Endoscopy.Tempered.matrixShell` takes this subgroup, the
   exponential chart with \(e(0)=1\) and the identity
   \(e(x)=\exp x\) on its source. It returns the shell hypothesis of
   `matrixHowe`: for each \(p\) with \(p^h\to 0\), lattice invariance
   and conic vanishing along the powers of \(p\) imply the local Howe
   bounds on the nilpotent cone. Its proof averages in tangent
   directions given by the exponential chart and then applies shell
   descent.
4. `Langlands.Endoscopy.Tempered.matrixMixedChart` gives the mixed chart
   estimate for \(e\). It also gives the equivariance
   \(e(g\cdot x)=g\,e(x)\,g^{-1}\) wherever both sides are defined.
5. `Langlands.Endoscopy.Tempered.matrixHowe` uses the invariant
   nondegenerate symmetric form \(\beta\), the identity relating the
   character of \(\pi\) to \(Q\) on tests transported through the chart,
   the two chart properties and the shell hypothesis. With these it
   shows that lattice invariance of
   \(R_k=\mathrm{dilateDistribution}(t_k^2,Q)\) implies the local Howe
   bounds for \(R_k\) on the nilpotent cone, which is the conclusion
   of the statement. Inside `matrixHowe`, the characteristic polynomial
   invariant of `nilpotentFiber` and the result `conicCharacter` give
   conic vanishing along the powers of a fixed element of norm less
   than one.
