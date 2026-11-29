# The Alexander–Whitney map in cohomological degrees zero through two

The module `Langlands.Cohomology.Bicosimplicial.AlexanderWhitneyLowDegree`
proves
[`AlexanderWhitneyLowDegreeQuasiIsoStatement`](AlexanderWhitneyLowDegreeStatement.md).
The theorem is `Langlands.Cohomology.Bicosimplicial.alexanderWhitneyLowDegreeQuasiIso`.
For every commutative ring \(R\), every functor
\(F\colon\Delta\times\Delta\to\mathrm{Mod}_R\) and every \(n\le 2\), it gives
`QuasiIsoAt (alexanderWhitney F) n`. Here `alexanderWhitney F` is the cochain
map from `totalComplex F` to `diagonalComplex F` constructed in
[the Alexander–Whitney cochain map](AlexanderWhitney.md).

The proof is a direct computation. It writes down an inverse map and two
homotopies in degrees \(0\) to \(3\) as explicit integer combinations of the
maps \(F(\alpha\times\beta)\), and checks every needed identity by evaluating
a Boolean function in the kernel. The checks use the reflective framework of
[formal operators on bicosimplicial objects](FormalOperators.md). The proof
involves no element of \(F\). The module proves the statement in degrees zero
through two only, not a general Eilenberg–Zilber theorem.

## Matrix descriptions

All definitions and lemmas below up to `homotopyEquiv` are in the namespace
`Langlands.Cohomology.Bicosimplicial.LowDegree`.

- `tot F n : Summands F ((totalComplex F).X n)` presents the degree-\(n\)
  term of the total complex as the direct sum of the \(F([p],[q])\) over the
  list `totS n` of bidegrees \((p,n-p)\), \(0\le p\le n\). The inclusions are
  `ιTotal` (`totι`, `tot_ι`), and the universal property is `totalDesc` with
  `total.hom_ext`.
- `diag F n` presents `(diagonalComplex F).X n` as the single summand
  \(F([n],[n])\), with the identity as inclusion (`diag_ι`).
- `ιTotal_totalComplex_d` computes the differential of the total complex on
  the summand \((p,q)\). It is \(\sum_k(-1)^kF(\delta_k\times\mathrm{id})\)
  into \((p+1,q)\) plus \((-1)^p\sum_j(-1)^jF(\mathrm{id}\times\delta_j)\)
  into \((p,q+1)\). The proof uses `total_d`, `d₁_eq`, `d₂_eq`, the sign
  lemmas `ε₁_up_ℕ` and `ε₂_up_ℕ`, and `bicomplex_d_f` and `bicomplex_X_d`.
- `totalComplex_d_eq`, `diagonalComplex_d_eq` and `alexanderWhitney_f_eq`
  identify the differentials \(d^{i,j}\) of both complexes (zero unless
  \(j=i+1\)) and the components of `alexanderWhitney F` with `interpM` of the
  matrices `DTot i j`, `DDiag i j` and `AWM`. In `AWM` the entry at
  \((p,q)\) is the front face `segList 0 p` paired with the back face
  `segList p q`. This follows `ιTotal_alexanderWhitney_f` and `awComponent`,
  rewritten with `subinterval_eq_ofList`.

## The comparison data

The tables `nablaTable`, `kTable` and `hTable` define the matrices `nabM`,
`kM` and `hM` through `lookup`:

- `nablaTable` is the shuffle map \(\nabla\) from the diagonal complex to the
  total complex in degrees \(0\) to \(3\). Its component
  \(F([n],[n])\to F([p],[q])\), \(p+q=n\), is the sum over the lattice paths
  from \((0,0)\) to \((p,q)\) of \(F\) applied to the pair of degeneracies
  traced by the path. A path has sign \((-1)^m\), where \(m\) counts the pairs
  of a vertical step before a horizontal step. This sign makes \(\nabla\)
  commute with the differential \(d_1+(-1)^pd_2\) of the total complex.
- `kTable` gives the components from degree \(2\) to \(1\) and from degree
  \(3\) to \(2\) of a homotopy \(k\) between `AW ≫ ∇` and the identity of the
  total complex. Composites are written in diagrammatic order: `AW ≫ ∇` is
  first `alexanderWhitney F`, then \(\nabla\). `hTable` gives the same
  components of a homotopy \(h\) between `∇ ≫ AW` and the identity of the
  diagonal complex. The components out of degrees \(0\) and \(1\) are
  zero.

Eilenberg and Zilber obtain the comparison of the two complexes by the method
of acyclic models (§2 of the 1953 article). The homotopy tables were computed
degree by degree in that manner. A term \(F(\alpha\times\beta)\) out of
bidegree \((p,q)\), from the part of the map still to be written as
`d ≫ k`, contributes \(F((0\star\alpha)\times\beta)\) out of
\((p+1,q)\). When \(p=0\) it also contributes \(F(0\times(0\star\beta))\) out
of \((0,q+1)\). On the diagonal it contributes
\(F((0\star\alpha)\times(0\star\beta))\). Here \(0\star\alpha\) has values
\(0,\alpha(0),\alpha(1),\dots\) and \(0\) is the map with value \(0\). The
proof does not depend on how the tables were found, only on the identities
below.

## The checks

For degrees \(i\to j\to k\), the Boolean functions compare normal forms of
matrix entries with `eqM`:

- `checkNabla i j`: \(\nabla\) commutes with the differentials from degree
  \(i\) to degree \(j\).
- `checkTot₂ i j k`: `AW ≫ ∇ = d ≫ k + k ≫ d + 𝟙` on the total complex in
  degree \(j\).
- `checkTot₀ i j`: `(AW ≫ ∇ - d ≫ k - 𝟙) ≫ d = 0` from degree \(i\) to
  \(j\).
- `checkTot₃ j k`: `d ≫ (AW ≫ ∇ - k ≫ d - 𝟙) = 0` from degree \(j\) to
  \(k\).
- `checkDiag₂`, `checkDiag₀` and `checkDiag₃` are the same three identities
  on the diagonal complex for `∇ ≫ AW` and \(h\).
- `check i j k` is the conjunction of these, and `check_spec` unpacks it.

With
`totalComplex_d_eq`, `diagonalComplex_d_eq`, `alexanderWhitney_f_eq`,
`interpM_comp`, `interpM_add`, `interpM_sub`, `interpM_id` and
`interpM_eq_of_eqM`, each check gives an equation of morphisms:
`nabla_comm`, `tot_comm₂`, `tot_h₀_f`, `tot_g_h₃`, `diag_comm₂`, `diag_h₀_f`
and `diag_g_h₃`. The morphisms are `nabla F n`, `homotTot F a b` and
`homotDiag F a b`, which are `interpM` of `nabM`, `kM` and `hM`.

## The homotopy equivalence and the conclusion

From `check i j k = true`, `homotopyEquiv F i j k` builds a Mathlib
`ShortComplex.HomotopyEquiv` between the short complexes
`(totalComplex F).sc' i j k` and `(diagonalComplex F).sc' i j k`:

- The forward map is the image of `alexanderWhitney F` under
  `shortComplexFunctor' i j k`. The inverse has components \(\nabla\) in
  degrees \(i\), \(j\), \(k\).
- In each of the two `ShortComplex.Homotopy` structures, \(h_1\) and \(h_2\)
  are the homotopy components from degree \(j\) to \(i\) and from \(k\) to
  \(j\).
- The end corrections are `h₀ = AW ≫ ∇ - d ≫ k - 𝟙` in degree \(i\) and
  `h₃ = AW ≫ ∇ - k ≫ d - 𝟙` in degree \(k\), and the same with `∇ ≫ AW`
  and \(h\) on the diagonal.
  With these choices `comm₁` and `comm₃` hold by `abel`. The conditions
  `h₀_f` and `g_h₃` are the `₀` and `₃` checks, and `comm₂` is the `₂` check.

`quasiIso_hom_of_homotopyEquiv` (namespace
`Langlands.Cohomology.Bicosimplicial`) shows that the forward map of a
homotopy equivalence of short complexes is a `ShortComplex.QuasiIso`. Its
inverse on homology is `homologyMap e.inv`, by
`Homotopy.homologyMap_congr`.

Finally, `alexanderWhitney_quasiIsoAt` treats \(n=0,1,2\) separately. It
rewrites `QuasiIsoAt` with `quasiIsoAt_iff'` for the triples
\((0,0,1)\), \((0,1,2)\) and \((1,2,3)\). Its hypotheses on
`ComplexShape.prev` and `ComplexShape.next` come from
`CochainComplex.prev_nat_zero`, `CochainComplex.prev_nat_succ` and
`CochainComplex.next`. The three closed instances of `check` are proved by
`decide +kernel`. The theorem `alexanderWhitneyLowDegreeQuasiIso` restates
this as `AlexanderWhitneyLowDegreeQuasiIsoStatement.{u, v}`.

## Sources

- S. Eilenberg and J. A. Zilber, *On Products of Complexes*, Amer. J.
  Math. 75 (1953), 200–204, §2: the natural chain equivalence by acyclic
  models, whose method the homotopy tables follow in low degrees. The
  retained source is `eilenberg-zilber-1953-products`, SHA-256
  `a184c3f85d47e53322c985f62a5bc0244041f1f556a21a28d137a67689b9280e`.
  [Original article](https://doi.org/10.2307/2372629)
- L. Grunenfelder and M. Mastnak, *Cohomology of abelian matched pairs
  and the Kac sequence*, J. Algebra 276 (2004), 706–736, Appendix A.2,
  Theorem A.3, and Appendix A.3: the cohomology comparison for
  bicosimplicial objects and its realization by the Alexander–Whitney
  formula, of which the theorem here is the case of \(R\)-modules in
  degrees zero through two, with a proof independent of the source's.
  The retained source is `grunenfelder-mastnak-2004-kac-sequence`, SHA-256
  `49439107f5b06bbe105453e6eeef4651521f8ae75f967a4246d4e675686b863a`.
  [Journal article](https://doi.org/10.1016/j.jalgebra.2003.07.024)
