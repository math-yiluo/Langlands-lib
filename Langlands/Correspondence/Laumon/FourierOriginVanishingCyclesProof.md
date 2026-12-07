# The vanishing cycles at the origin of the Fourier transform of a perverse complex

The theorem `fourierOriginVanishingCycles` proves `FourierOriginVanishingCyclesStatement`
(Laumon (1987), (2.3.2) and Proposition (2.3.2.1) (iii)). Let \(k\) be a finite field, \(\ell\)
a prime different from its characteristic and \(\psi\) a nontrivial additive character. There
is a system of vanishing-cycles maps on the finite chart over the origin such that, for every
functor \(K\) to bounded constructible complexes on the line whose values have perverse Weil
realization, there are:

- a functor \(V\) to lisse sheaves on the punctured origin trait \(\eta_0\);
- a natural map \(q:\mathcal F_\psi(K)|_{T_0}[-1]\to j_{0!}V\) that is, at each object, the
  second arrow of a distinguished triangle whose first vertex is pulled back from
  \(\operatorname{Spec}k\);
- linear isomorphisms \(\theta_X\) from the monodromy representation of \(V X\) to
  \(R^{-1}\Phi(B_{K X}[1])_{(\infty,\bar s)}\) on the finite chart, which intertwine the
  arithmetic Galois action with the action of the system and carry the stalk maps of \(V\) to
  the maps induced by \(K\).

## Proof

The proof applies `fourierOriginVanishingCyclesReduction` (module
`FourierOriginCyclesReduction`) to two theorems:

- `curvePerverseOriginGenericCone` (module `CurvePerverseOriginGenericConeProof`): the generic
  specialization cone of a curve-perverse complex at the origin is a lisse sheaf in degree
  \(-1\);
- `fourierOriginFiniteChartComparison` (module `FourierOriginChartComparison`): for the system
  `chartConeMaps` on the finite chart, every degree-zero lisse representative of the shifted
  generic cone of the Fourier transform has natural equivariant identifications with the
  finite-chart vanishing stalks.

The reduction applies the first theorem to the Fourier transforms, which are curve-perverse
by `isCurvePerverse_boundedConstructibleArithmeticFourier`. This gives the lisse lift \(V\),
the map \(q\) and the triangles (`exists_originSpecializationLisseLift`). The second theorem
then gives the identifications \(\theta\), so the system in the statement is `chartConeMaps`.
