# Comparing the discrete spectrum with actions constructed from local packets

`LocalAssemblyStatement` is an analytic reduction for the Hecke module
formulas in Arthur, *The Endoscopic Classification of Representations*,
§1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok,
arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8). It combines
the restricted product construction in `AdelicModelsStatement`, the test
families of `SliceFamilyStatement` and the comparison in
`SliceAssemblyStatement`. These results and the statements they use are
hypotheses in `LocalAssemblyTheorems`.

## Data before forming the product

Fix a simple stage with `AssemblyInputs`, coverage by levels, local
involutions and `CompactAt` at every infinite place. For **each** linear
parameter give a `LocalPacket`. This fixes the local paired packets, the
unramified occurrences, the finite additive component group, its localization
maps, a character and a finite copy type. The local models give admissible
actions at infinity and unitarizable admissible smooth models at finite
places. Outside an initial finite set of finite places there is a unique
unramified occurrence, its pairing is trivial, and the prescribed unit
subgroup has a one-dimensional fixed space there and zero fixed space for
every other occurrence. Specify Haar measures at infinity and on the initial
finite set.

`LocalPacket.Transfers` applies to every compatible Haar factorization
extending these measures and every admissible level containing the initial
set. The radius and class come from the given linear parameter. At each
such level require one of the following comparisons.

* `EllipticAt` requires empty proper selection and a component group killed
  by two. The finite endoscopic list covers the active terms. Its lift
  orbits have the indexing, stabilizers and kernel orders in `EllipticOrbits`,
  and its weights are the specified endoscopic coefficients. For a symmetric
  level test with a separated presentation and matching finite Schwartz–Bruhat
  factors, require a matching tuple zero on the inactive entries of the list.
  Each listed component is a sum over its lifts. Each summand uses the
  reciprocal part count, the given character at the translated element,
  and the product of the local pairing sums there. The trace values are
  those of the archimedean actions and the original smooth distributions.
* `ProperAt` requires an empty copy type, `Single`, descent and reciprocal
  proportionality for the component forms. At each symmetric level test
  it requires a matching tuple with both expansions of `ProperExpansions`,
  including the actual regular Weyl contribution of the ordinary model.

## Conclusion

There are integrated actions for all restricted occurrences of all these
packets. `Realizes` gives completing local factors and a family of test slices
for each parameter, with the actions coming from the corresponding Hilbert
products. Adjoining these actions preserves the specified packet, sign,
localization and copy data. For the resulting models the statement gives
`Matches` at each parameter and `Assembled` for the family. This includes
the two trace sums, the decomposition and an isometric equivalence of the
whole discrete space with the Hilbert sum of selected copies, respecting
the closed fibres and intertwining all locally symmetric Hecke tests.

The transfer comparisons and spectral inputs are hypotheses. Applications
must still identify the local packets, sign and copy counts for the chosen
group and embedding. The statement makes no assertion separating individual
representatives in an outer orbit.
