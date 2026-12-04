# Singular cochains compute the global sections of their sheafification

This module proves `Langlands.Cohomology.SingularCochainGlobalSectionsStatement`.
Its final theorem `Langlands.Cohomology.singularCochainGlobalSections` has exactly
that proposition as its type. For a paracompact Hausdorff space `X`, a commutative
ring `R` and an `R`-module `M`, the comparison `globalComparison R M X` is a
quasi-isomorphism. This map goes from the `M`-valued singular cochains of `X`
(viewed as the open subspace `⊤`) to the global sections of the degreewise
sheafification `sheafComplex R M X`. In each degree it is the canonical map
`toSheafify` of the presheaf of singular cochains, evaluated at `⊤`.

The argument is the classical one: Petersen, *A remark on singular cohomology and
sheaf cohomology*, §1.4–1.5, and Bredon, *Sheaf Theory*, Theorem I.6.2 for
surjectivity. The chain-level input is the theorem of small simplices in cochain
form, `Langlands.Topology.SingularChain.exists_cobd_eq`
(`Langlands.Topology.SmallSimplices`).

## Values on continuous simplices

The singular cochains of `complex R M Y` are functions on the simplices of the
simplicial set `TopCat.toSSet.obj Y`. `valueOn c σ` evaluates a cochain `c` on a
continuous map `σ : C(simplex n, Y)` through `TopCat.toSSetObjEquiv` (`sing`,
`evalAt`), where `simplex n` is the standard simplex of
`Langlands.Topology.SingularChain`.

* `valueOn_ext`: cochains with the same values are equal.
* `exists_valueOn_eq`: every function on continuous simplices is the family of
  values of a cochain.
* `valueOn_d`: the values of the differential are given by the coboundary formula,
  `valueOn (d c) = cobd n (valueOn c)`. The differential of `complex R M Y` is the
  alternating coface map `AlternatingCofaceMapComplex.objD`, and the coface maps
  of the singular simplicial set precompose with the face maps `face i`.

For an open set `V`, the restriction map of the presheaf `presheafComplex R M X`
along `V ⟶ ⊤` precomposes continuous simplices of `V` with the inclusion into
`⊤`; this holds by definition. `LiesIn X O σ` says that a simplex of `⊤` takes
values in `O`, and `restrictSimplex V σ h` views such a simplex as a simplex of
`V`.

* `restrict_eq_restrict_iff`: two global cochains have the same restriction to
  `V` if and only if they agree on all simplices lying in `V`.
* `restrict_eq_zero_iff`: likewise for vanishing restrictions.
* `toSheafify_restrict`: `toSheafify` commutes with restriction (naturality).

## The kernel

`globalComparison_f_eq_zero_iff` shows that a global cochain `c` lies in the kernel
of the comparison map if and only if it is locally zero: every point has an open
neighbourhood `V` such that `c` vanishes on all simplices lying in `V`.

* If `c` maps to zero, then `c` and `0` have the same image under `toSheafify`.
  Since `toSheafify` is locally injective, `Presheaf.equalizerSieve_mem` gives,
  around every point, an open set on which the restrictions of `c` and `0`
  agree. `restrict_eq_zero_iff` translates this.
* Conversely, the restrictions of the image of `c` to the open sets `V` vanish by
  `toSheafify_restrict` and `restrict_eq_zero_iff`, so the image of `c` is zero by
  `TopCat.Sheaf.eq_of_locally_eq'`.

## Surjectivity

`globalComparison_f_surjective` shows that the comparison map is surjective in each
degree when `X` is paracompact and Hausdorff. Let `s` be a global section of the
sheafification.

1. `toSheafify` is locally surjective (`Presheaf.imageSieve_mem`). So every point
   `x` has an open neighbourhood `V x` and a cochain `t x` on `V x` whose image is
   the restriction of `s`.
2. Extend `t x` by zero to a global cochain `a x`. On a simplex lying in `V x`, its
   value is the value of `t x` on the corresponding simplex of `V x`; elsewhere it
   is `0` (`exists_valueOn_eq`). The restriction of `a x` to `V x` is `t x`.
   Hence the image of `a x` restricted to any `W ≤ V x` is the restriction of `s`.
3. For two points `x`, `x'`, the images of `a x` and `a x'` on `V x ⊓ V x'` are
   equal. Local injectivity (`Presheaf.equalizerSieve_mem`) then gives, around
   each point of `V x ⊓ V x'`, an open set on which `a x` and `a x'` agree on all
   simplices lying there.
4. `Langlands.Topology.exists_compatible_nbhds`
   (`Langlands.Topology.ParacompactCompatibleNeighborhoods`) is applied to the
   relation "`a` and `b` agree on all simplices lying in `O`". It gives open
   neighbourhoods `W y ∋ y` and indices `j y` with `W y ⊆ V (j y)`. Moreover,
   `a (j y)` and `a (j z)` agree on `W y` whenever `W y` meets `W z`.
5. Define the global cochain `c` as follows. On a simplex `σ` lying in some `W z`,
   its value is the value of `a (j z)`, for a chosen such `z`; otherwise it is `0`.
   If `σ` lies in `W y`, the chosen `W z` meets `W y` at the image of a vertex, so
   `c` agrees with `a (j y)` on all simplices lying in `W y`.
6. Hence the image of `c` restricted to `W y` equals the image of `a (j y)`, which
   is the restriction of `s` by step 2. By `TopCat.Sheaf.eq_of_locally_eq'`, `c`
   maps to `s`.

## Exactness of the kernel

* `eq_zero_of_globalComparison_f_eq_zero`: a locally zero `0`-cochain vanishes. A
  `0`-simplex lies in a neighbourhood of its only point.
* `exists_d_eq_of_globalComparison_f_eq_zero`: a locally zero `(k + 1)`-cocycle
  `x` is `d y` for a locally zero `k`-cochain `y`. Let `𝒰` be the family of the
  open sets `{p | p.1 ∈ V}` of `⊤` for which `x` vanishes on all simplices lying in
  `V`. Since `x` is locally zero, `𝒰` covers `⊤`, and `x` vanishes on the
  `𝒰`-small simplices. By `valueOn_d`, `cobd (k + 1) (valueOn x) = 0`.
  `exists_cobd_eq` gives a function `b` vanishing on `𝒰`-small simplices with
  `cobd k b = valueOn x`. The cochain `y` with values `b` is locally zero and
  satisfies `d y = x` by `valueOn_d` and `valueOn_ext`.

## The final theorem

`Langlands.Cohomology.AcyclicKernel.quasiIso_of_surjective`
(`Langlands.Cohomology.QuasiIsoOfAcyclicKernel`) applies: the comparison map is
surjective in each degree, and its kernel complex is exact. In degree `0` the
kernel is zero (`CochainComplex.prev_nat_zero`). In degree `k + 1` the exactness
is `exists_d_eq_of_globalComparison_f_eq_zero` (`CochainComplex.prev_nat_succ`).
Hence `globalComparison R M X` is a quasi-isomorphism.
