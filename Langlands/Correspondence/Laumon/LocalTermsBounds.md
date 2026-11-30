# Finiteness of the local terms on curves

Module `Langlands.Correspondence.Laumon.LocalTermsBounds`, namespace `Langlands.Henniart.Laumon`.
It imports `Langlands.Correspondence.Laumon.LocalTermsSwan` and weil-conjectures'
`WeilConjectures.WeilSheaf.LisseLocusDimension`. It proves the finiteness clauses of
`LocalTermsStatement` (Laumon 1987, (2.2.1), pp. 155–156; Raynaud 1965, §2, p. 131): finite
dimension of generic stalks, finite support in the degree of the four sums defining `r(K)`,
`s_z(K)`, `r_z(K)` and `χ_c(X_k̄, K)`, and a common lisse open for all cohomology sheaves. It also
proves the topological fact behind the finiteness in the closed point: on a curve, a nonempty
open has finite complement.

## Topology

- `finite_compl_of_topologicalKrullDim_le_one`: in an irreducible Noetherian quasi-sober `T₀`
  space of Krull dimension at most one, the complement of a nonempty open `U` is finite. Each
  point `x ∉ U` is closed: the irreducible closed set `closure {x}` is either minimal, and then
  equal to `{x}`, or maximal, and then the whole space, which would put the points of `U` in
  `closure {x}` and hence `x` in `U`. The closed set `Uᶜ` is a finite union of irreducible
  closed sets. Each is the closure of its generic point, which lies outside `U` and is therefore
  closed, so each is a single point.
- `finite_compl_of_smoothOfRelativeDimension_one`: on an integral scheme `X` over a field that is
  smooth of relative dimension one, locally of finite type and quasi-compact, the complement of
  a nonempty open is finite. `X` is Noetherian, and weil-conjectures'
  `topologicalKrullDim_le_of_smoothOfRelativeDimension` bounds its dimension by one.

## Cohomology sheaves

Let `K` be a bounded constructible `ℓ`-adic complex on a scheme `X`.

- `exists_isZero_curveCohomologySheaf`: there are integers `a` and `b` such that `𝓗^i K = 0` for `i < a` and
  `i > b`, by the definition of bounded constructible complexes.
- `isAdicConstructibleSheaf_curveCohomologySheaf` in `CohomologySheafConstructible`: on a Noetherian scheme each `𝓗^i K` is a
  constructible `ℓ`-adic sheaf (weil-conjectures'
  `isAdicConstructibleSheaf_of_isConstructibleModuleObject`).

For `X` integral:

- `isZero_genericStalk`: the generic geometric stalk of the zero sheaf is zero;
- `finiteDimensional_genericStalk`: the generic geometric stalk of a constructible sheaf is
  finite-dimensional. It is the space of global sections of the constructible pullback to
  `Spec K(X)^alg`.
- `finite_support_finrank_genericStalk`: only finitely many `𝓗^i K` have a nonzero generic
  stalk, so the sum defining `r(K)` has finite support;
- `finite_support_sheafSwan`: at every point `z`, only finitely many `𝓗^i K` have a nonzero Swan
  conductor (`sheafSwan_eq_zero_of_isZero`), so the sum defining `s_z(K)` has finite support;
- `exists_isAdicLisseSheaf_curveCohomologySheaf`: on a Noetherian integral scheme there is one
  nonempty open `U` on which every `𝓗^i K` is lisse. Each `𝓗^i K` is lisse on a dense open
  (weil-conjectures' `exists_dense_isAdicLisseSheaf`). Finitely many of these opens, for
  `a ≤ i ≤ b`, meet in a nonempty open because `X` is irreducible. The remaining `𝓗^i K` are
  zero, and the zero sheaf is lisse.

## Weil complexes

Let `X` be a scheme over a finite field `k₀`, and `ℓ` a prime invertible in `k₀`.

- `exists_isZero_weilHomologySheaf`: the cohomology sheaves of a Weil complex vanish outside a
  finite range of degrees. Weil complexes are bounded by definition.
- `finrank_stalk_eq_zero`: the stalk at a closed point of the zero Weil sheaf has dimension zero;
- `finrank_globalSections_eq_zero`: the global sections of the zero Weil sheaf have dimension
  zero.

## Supports

For a bounded constructible complex `K` on a separated `k`-scheme `X` of finite type, with `k`
finite and `ℓ` invertible in `k`:

- `finite_support_stalkDimension`: at every closed point `z`, only finitely many `i` have
  `dim (𝓗^i K)_z̄ ≠ 0`, where `𝓗^i` is taken of the Weil realization of `K` on `X_k̄`. So the
  sum defining `r_z(K)` has finite support.
- `finite_support_compactCohomologyDimension`: only finitely many `n` have
  `dim H^n_c(X_k̄, K) ≠ 0`, so the sum defining `χ_c(X_k̄, K)` has finite support. The compactly
  supported cohomology is the global sections of the cohomology sheaves of the Weil complex
  `Rf_! K` on `Spec k`, which vanish outside a finite range.
