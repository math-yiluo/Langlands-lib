# Cartan–Serre finiteness in degree one on complex projective space

`ProjectiveSpaceAnalyticCohomologyFinitenessStatement` states that for every
natural number \(n\) and every coherent holomorphic module \(F\) on
\(\mathbf P^n(\mathbf C)\), the space \(H^1(\mathbf P^n(\mathbf C),F)\) is
finite-dimensional over \(\mathbf C\).

`complexAnalyticModuleToComplexSheaf` first regards sections over each open as
modules over the ring of global holomorphic functions, using restriction of
global functions to that open. It then restricts scalars along the map sending a
complex number to its constant global holomorphic function.
`complexAnalyticModuleCohomology` applies `ordinaryCohomology` to this sheaf of
complex vector spaces. Lean expresses finite dimension by `Module.Finite ℂ`.

The statement specializes the Cartan–Serre finiteness theorem for coherent
analytic sheaves on compact complex manifolds to complex projective space and
degree one. Serre uses this finiteness in the proof of Lemme 8 to stabilize the
first cohomology dimensions of the twists of a coherent analytic sheaf.

- H. Cartan, *Un théorème de finitude*, Séminaire Henri Cartan 6 (1953–1954),
  exposé 17, opening theorem on p. 17-1 and proof in §3.
  [Numdam](https://www.numdam.org/item/SHC_1953-1954__6__A17_0/)
- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier
  6 (1955–1956), n° 16, pp. 24–26.
  [Numdam](https://www.numdam.org/item/AIF_1956__6__1_0/)
