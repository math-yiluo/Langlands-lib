# Formal operators on bicosimplicial objects

The module `Langlands.Cohomology.Bicosimplicial.FormalOperators` gives a
sufficient condition for identities between integer combinations of the maps
\(F(\alpha\times\beta)\) of a functor \(F\colon\Delta\times\Delta\to\mathcal C\)
into a preadditive category. The condition is an equality of finite lists,
which `decide` can check. Here \(\Delta\) is `SimplexCategory`. Everything lives in the namespace
`Langlands.Cohomology.Bicosimplicial.Formal`. The module has no external
mathematical source. It is a bookkeeping device for the explicit computations
in [the low-degree Alexander–Whitney comparison](AlexanderWhitneyLowDegree.md).

## Maps of `SimplexCategory` as lists

- `ofList m n l : ⦋m⦌ ⟶ ⦋n⦌` is the monotone map whose value at \(i\) is
  \(\min(n,\max(l_0,\dots,l_i))\), with missing entries read as \(0\)
  (`pmax`, `valOf`). Taking the prefix maximum and truncating at \(n\) make
  every list define a morphism.
- `eq_ofList` shows that a morphism whose values are given by a monotone
  function \(g\) equals `ofList` of the list \(g(0),\dots,g(m)\).
- `ofList_comp` shows that composition corresponds to `compList`, the list of
  values of the composite, with no hypothesis on the lists. `ofList_range`
  shows that the identity is `List.range (n + 1)`.
- `δ_eq_ofList` writes the coface `δ i` as `ofList` of `deltaList n i`.
  `subinterval_eq_ofList` writes `SimplexCategory.subinterval j l` as
  `ofList` of `segList j l`, the list \(j, j+1, \dots, j+l\).

## Formal combinations

A `Term` is an integer coefficient with a pair of lists of natural numbers.
Through `ofList`, the pair encodes a morphism of \(\Delta\times\Delta\).
Different pairs can encode the same morphism. For example, with target
\([0]\) every list encodes the unique map. A formal combination is a list of
terms.

- `compT` and `compL` compose terms and combinations between given bidegrees.
- `normalize` sorts the terms of a combination lexicographically by their
  pairs of lists (`listLt`, `keyLt`). It adds the coefficients of terms with
  identical pairs of lists and drops zero coefficients (`ins`). Terms whose
  pairs differ stay separate even when they encode the same morphism.
- `termMap F s t x` is \(F(\alpha\times\beta)\colon F([s_1],[s_2])\to
  F([t_1],[t_2])\) for the maps \(\alpha,\beta\) encoded by \(x\).
  `interp F s t L` is the corresponding sum \(\sum c\cdot
  F(\alpha\times\beta)\).
- Interpretation respects concatenation, negation and composition
  (`interp_append`, `interp_neg`, `interp_comp`). `interp_normalize` shows that
  it is unchanged by normalization. Hence `interp_eq_of_normalize_eq`: two
  combinations with the same normal form have the same interpretation. Equal
  normal forms are therefore a sufficient finite-list check for equality after
  interpretation, but not a necessary one.

## Matrices between direct sums

- A `Mat` assigns a formal combination to each pair of bidegrees. The module
  defines `addM`, `negM`, `subM`, `idM`, `zeroM`, `mulM` (summing over a given
  list of intermediate bidegrees) and `eqM`. `eqM` is the Boolean check that
  two matrices have equal normal forms at every pair of bidegrees from two
  given lists.
- `Summands F X` presents an object \(X\) as a direct sum of the
  \(F([s_1],[s_2])\) over a duplicate-free list `S` of bidegrees. It consists
  of inclusions `ι`, a construction `desc` of maps out of \(X\) with prescribed
  restrictions (`ι_desc`), and joint epimorphicity of the inclusions
  (`hom_ext`).
- `interpM A B M : X ⟶ Y` is the morphism with matrix \(M\) for presentations
  `A` of \(X\) and `B` of \(Y\). The lemmas `interpM_comp`, `interpM_add`,
  `interpM_neg`, `interpM_sub`, `interpM_zero` and `interpM_id` show that
  `interpM` turns `mulM`, `addM`, `negM`, `subM`, `zeroM` and `idM` into
  composition, sum, negation, difference, zero and identity.
- `interpM_eq_of_eqM` gives `interpM A B M = interpM A B M'` from
  `eqM A.S B.S M M' = true`. This is how a closed Boolean computation proves an
  equality of morphisms.
