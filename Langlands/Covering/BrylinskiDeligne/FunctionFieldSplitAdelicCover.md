# The adelic cover of a split reductive group over a function field

Let \(F\) be a function field over a finite field \(k\) containing a
primitive \(n\)-th root of unity, for a positive integer \(n\)
(`[NeZero n]`, `hζ : (primitiveRoots n F).Nonempty`), and let \(S\) be a
central extension \(1\to K_2(F)\to E\to G(F)\to1\) of the rational points of
a pinned split connected reductive group \(G\) over \(F\), presented as a
`SplitK2Cover.SteinbergTorusCover` (from
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover`). The module
`Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover`
specializes the generic construction of
`Langlands.Covering.BrylinskiDeligne.SplitAdelicCover` to the places of
\(F\). It states that almost all integral subgroups of the local covers meet
\(\mu_n(F)\) trivially (`IntegralLiftStatement`), and it does not prove this
statement. Assuming it, the module gives the adelic cover

\[
  1\to\mu_n(F)\to\overline G(\mathbb A_F)\to
    \prod\nolimits'_v G(F_v)\to1 ,
\]

a central extension of the restricted product of the groups \(G(F_v)\) over
all places \(v\) of \(F\), together with its splitting over \(G(F)\). The
declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover`.

## Sources

* J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
  \(K_2\)*, Publ. Math. IHÉS 94 (2001), §10.4–§10.7, printed pp. 70–72.
  Let \(F\) be a global field, \(G\) a linear algebraic group over \(F\),
  and \(\mathcal E\) a multiplicative \(\mathbf K_2\)-torsor on \(G\).
  From these data, (10.4.3) gives a topological central extension of
  \(G(\mathbb A)\) by the roots of unity \(\mu\) of \(F\), canonically split
  over \(G(F)\). Section 10.5 extends \(G\) to a group scheme and
  \(\mathcal E\) to a multiplicative \(\mathbf K_2\)-torsor on that group
  scheme away from a finite set \(S_1\) of places. For \(S_1\) sufficiently
  large, §10.7 uses this model to lift \(G(\mathcal O_v)\) into the local
  extension of \(G(F_v)\) by \(\mu_v\) at closed points \(v\) outside
  \(S_1\). When \(\mu_v\) has order prime to the residue characteristic,
  \(K_2(\mathcal O_v)\) maps trivially to \(\mu_v\), so the lifting meets
  \(\mu_v\) trivially.
  For a function field the prime-to-residue-characteristic condition
  holds at every place, since the roots of unity of \(F_v\) identify with
  those of its finite residue field.
* W. T. Gan and F. Gao, *The Langlands–Weissman program for
  Brylinski–Deligne extensions*, Astérisque 398 (2018), §13.1, printed
  pp. 243–244, describe the adelic cover for a number field \(k\) with
  \(|\mu_n(k)|=n\):
  \(\overline G(\mathbb A)=\prod'_v\overline G_v/\{(\zeta_v)\in\oplus_v
  \mu_n(k_v):\prod_v\zeta_v=1\}\), the restricted product being taken with
  respect to splittings \(s_v\colon G(\mathcal O_v)\to\overline G_v\) at
  almost all \(v\). The module uses the same description for a function
  field, which Gan–Gao do not treat.

As in `Langlands.Covering.BrylinskiDeligne.FunctionFieldTorusAdelicCover`,
the degree \(n\) is fixed and every local symbol takes values in
\(\mu_n(F)\). Brylinski–Deligne (10.4.1) use the full groups \(\mu_v\) of
roots of unity of \(F_v\) as local kernels and map them to \(\mu\) by the
\([\mu_v:\mu]\)-th powers.

## The data at the places

The module takes the following data from
`Langlands.KTheory.FunctionFieldHilbertSteinberg`,
`Langlands.Covering.KazhdanPatterson.KPCurveAdelicCover` and
`Langlands.Covering.BrylinskiDeligne.FunctionFieldTorusAdelicCover`.

* The index set is `AlgebraicCurve.Place k F`, the places of \(F\). The
  field at \(v\) is the completion `curvePlaceCompletion v`. Its field and
  \(F\)-algebra structures are the named families
  `curvePlaceCompletionField` and `curvePlaceCompletionAlgebra` of
  `FunctionFieldTorusAdelicCover`, used as local instances.
* The Steinberg symbol at \(v\) is `curvePlaceSteinbergSymbol hζ v`, the
  Hilbert symbol of degree \(n\) of \(F_v\) with values in
  \(\mu_n(F)=\) `rootsOfUnity n F`. The adelic kernel is \(\mu_n(F)\), and
  the homomorphism from each local kernel to it is the identity.
* The subring at \(v\) is `Langlands.KazhdanPatterson.kpCurveIntegralRings v`,
  the valuation ring of \(F_v\).
* The subgroup of units at \(v\) is `curvePlaceUnits v`, the units of the
  valuation ring.

A family `L : ∀ v, LocalData S (curvePlaceCompletion v) (Ev v)` of local
data (`SplitAdelicCover.LocalData`) consists, at each place, of a base
change of the pinnings to \(F_v\), Chevalley data over \(F_v\), a cover of
\(G(F_v)\) by \(K_2(F_v)\) for the base-changed bisector datum, and a change
of field from \(S\) to it. With these data, `SplitAdelicCover` defines the
local cover at \(v\), the push-out of the cover of \(G(F_v)\) along the
Hilbert symbol (`SplitAdelicCover.localCover`, an extension of \(G(F_v)\) by
\(\mu_n(F)\)), and its integral subgroup
`SplitAdelicCover.integralLift L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings curvePlaceUnits v`.
That subgroup is generated by the root lifts \(\tilde x_a(t)\) with \(t\) in
the valuation ring and by the lifts of the points \(y(u)\) of the torus, for
\(y\) a cocharacter and \(u\) a local unit. The Hilbert symbol is trivial on
pairs of local units at every place (`curvePlaceSteinbergSymbol_units`), so
these lifts are the values of the distinguished section of the torus cover
on the subgroup generated by the points \(y(u)\).

`eventually_algebraMap_mem_integralRings`: every \(t\in F\) lies in the
valuation ring of \(F_v\) for almost all \(v\) (the restricted-product
condition of `curvePlaceAdeleDiagonal k F t`).

## The statement

`IntegralLiftStatement.{u, v, w}` says: for every function field \(F\) over
a finite field \(k\), both in universe `u`, every \(n\) with a primitive
\(n\)-th root of unity in \(F\), every pinned split group \(G\) over \(F\)
with the data of a `SteinbergTorusCover` (the simply connected cover of the
derived group with its pinning `q`, Chevalley Lie data `CD`, a Chevalley
model `M`, a Weyl-invariant quadratic form `Q`, a bisector datum `δ`), every
cover `S : SteinbergTorusCover q M δ E` with `E` in universe `v`, and every
family `L` of local data at the places of \(F\) with groups `Ev v` in
universe `w`, for all places \(v\) outside a finite set the preimage of the
integral subgroup at \(v\) under the inclusion of \(\mu_n(F)\) into the
local cover is trivial:

```
∀ᶠ v in cofinite,
  (integralLift L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings curvePlaceUnits v).comap
    (localExtension L (curvePlaceSteinbergSymbol hζ) v).inl = ⊥
```

This is the hypothesis `hL` of the adelic cover of `SplitAdelicCover` for
these data. It differs from the lifting of \(G(\mathcal O_v)\) of
Brylinski–Deligne §10.7 in two ways. First, the subgroup at \(v\) is the
subgroup of the local cover generated by the root lifts
\(\tilde x_a(t)\) with \(t\) in the valuation ring and by the lifted unit
values; it is not the image of a lifting of the points of an integral
model of \(G\), and no integral model of \(G\) occurs. Second, the local
covers are built from an arbitrary family of local data at every place,
not from a multiplicative \(\mathbf K_2\)-torsor over an integral model;
the finite set of excluded places may depend on all of these data. The
statement thus says that, at almost all places, these generators produce
no nontrivial element of \(\mu_n(F)\) in the local cover. The
characteristic of \(F\) does not divide \(n\), since \(F\) contains a
primitive \(n\)-th root of unity, and the Hilbert symbols are trivial on
pairs of local units at every place (`curvePlaceSteinbergSymbol_units`).
The module states `IntegralLiftStatement` and does not prove it.

## The adelic cover and its splitting

The finite field \(k\) is an explicit argument throughout this
construction. The underlying adelic group `AdelicPoints k hζ L` uses the
curve-place data directly. Starting with `Cover`, the constructions and
their lemmas take `hI : IntegralLiftStatement.{u, v, w}` and apply the
generic declarations of `SplitAdelicCover` with `hL := hI hζ L`. The
hypotheses of the diagonal homomorphism there are
`eventually_algebraMap_mem_integralRings`,
`eventually_curvePlaceSteinbergSymbol_units` (the Hilbert symbols are
trivial on pairs of local units) and
`eventually_units_map_mem_curvePlaceUnits` (every element of \(F^\times\)
is a local unit almost everywhere); the reciprocity law is
`finprod_curvePlaceSteinbergSymbol`, the product formula
\(\prod_v(a,b)_v=1\) for \(a,b\in F^\times\).

* `AdelicPoints k hζ L` is the restricted product over all places of the
  groups \(G(F_v)\), relative to the images of the integral subgroups.
* `Cover k hζ L hI` is the restricted product of the local covers relative
  to the integral subgroups, modulo the finitely supported families of
  roots of unity \((\zeta_v)_v\) with \(\prod_v\zeta_v=1\).
* `extension k hζ L hI` is it as an extension of `AdelicPoints k hζ L` by
  \(\mu_n(F)\); `central` says that it is central.
* `ofLocal k hζ L hI v` is the homomorphism from the local cover at \(v\)
  to the adelic cover. It is the identity on \(\mu_n(F)\) (`ofLocal_inl`)
  and injective (`ofLocal_injective`).
* `diagonal k hζ L hI : E →* Cover k hζ L hI` is the diagonal homomorphism,
  the class of the family of local images of an element of \(E\).
* `rationalLift k hζ L hI : rationalPoints G →* Cover k hζ L hI` is the
  splitting over \(G(F)\). Composed with \(E\to G(F)\) it is the diagonal
  homomorphism (`rationalLift_rightHom`), and it is the only homomorphism
  with this property (`rationalLift_unique`).
* `diagonal_inl`: the diagonal homomorphism is trivial on \(K_2(F)\)
  (Hilbert reciprocity).
* `extension_rightHom_rationalLift`: the splitting lies over the diagonal of
  \(G(F)\): the component at \(v\) of the image of \(g\in G(F)\) in
  `AdelicPoints k hζ L` is the scalar extension of \(g\) to \(F_v\).
* `rationalLift_injective`: the splitting is injective.

## Scope

The construction is group-theoretic. The topology of the adelic cover and
the identification of `AdelicPoints k hζ L` with the points of \(G\) in the
adèle ring of \(F\) lie outside the module.

## Proofs

`eventually_algebraMap_mem_integralRings` is the restricted-product
condition of `curvePlaceAdeleDiagonal k F t`. The definition
`IntegralLiftStatement` specializes the premise `hL` of `SplitAdelicCover`
to curve places and quantifies over the function-field and cover data.
The adelic constructions and their lemmas apply the corresponding
declarations of `SplitAdelicCover` to these data. In particular,
`diagonal_inl` uses `SplitAdelicCover.diagonal_inl_eq_one`, and
`rationalLift_injective` supplies `nonempty_curvePlace` from
`FunctionFieldTorusAdelicCover` to the generic injectivity theorem.
