# Applying the induction order at one occurrence

`DescentEndpointApplicationStatement` states the conditional comparison
for a selected occurrence $i$ at a fixed set of places. It uses the order
in MW VI.5.8, pp. 703–704, with the bounds and identity case of III.6.1–3,
pp. 375–383. The conclusion gives the row comparison on the restricted
locus and the equality of the endoscopic and invariant coefficients on
good nonexceptional parameters of $i$, as needed for VII.3.5.

`ChartData` supplies chambers, continuous Weyl actions, a torus and finite
eligible classes, principal support, rational geometry and arithmetic,
and the two covering charts of VII.5.8–9, pp. 828–833. It does this at
$i$ and the inner occurrences on the locus of VII.3.7, p. 794, outside the
exceptional set. Each chart carries `Evidence` for its own nonstandard
triple and its actual normalized pair. All the covering tests, components,
branch factors and product decompositions are those of `DescentEndpoint.Charts`.
The parameter diagrams and descent germ conditions come from `SupportData`.

The non-inner clause of `Evidence` is the conclusion of
`DescentGeometryBoundsStatement` at `W : DescentGeometry.Row (E.P.data E.i) p r.T`.
More explicitly, suppose that the row condition of `Charts` gives the
inner clause `hi` and, on a non-inner occurrence, a witness `W` with
`hw : W.Realized`. If `realized hn` supplies this witness and its
realization, apply `bounds : DescentGeometryBoundsStatement` with its
nine geometric inputs to form the evidence for this chart.

```lean
⟨hi, fun hn => (realized hn).elim (fun W hw =>
  bounds profiles cycles fits host centre fold norm transport mark W hw)⟩
```

One keeps `r`, its coordinates, the branch terms and every other
conjunct of `Charts` unchanged. The inner clause is separate geometric
data and does not follow from the numerical bounds.

* At an inner occurrence `models` chooses the selection $N$ realizing the
  designated common charts $J$. `Evidence` requires designation and
  `Identity`. They give `Diagonal` for this measured model without a
  nonstandard induction hypothesis. This applies also when $i$ is inner.
* Every needed non-inner occurrence equals $i$. Here `models` uses the
  original $M$. `Evidence` supplies `DescentRank.Weak` at the ambient
  dimension $n$ and, for a particular triplet, positivity of $n$ and
  `DescentStrict.Geometry` over the same pair. `DescentWeakStatement`
  gives the numerical inequality for `Range`. In the particular case,
  the class of the pair is the nonexceptional parameter being compared,
  so the strict result gives cost below $n$. Otherwise the cost is below
  $n+1$. The premise `M.Below (limit (S.input i).X)` in this latter case
  already includes VI.5.6 at cost $n$.

In dimension zero a non-inner nonparticular host can therefore use
cost zero after that comparison. A particular row would require positive
dimension. No row evidence is required on an empty fibre of triples.

`ApplicationInputs` collects the stated comparisons for the endpoint,
charts, corrected average, support and triangular recursion. The rows
obtained by the chart comparison give `OnLocus` without any strict bound
on the inner family. `DescentEndpointRestrictedStatement` then uses the
reciprocal expansion with the original transfer coefficients. The
geometric evidence and chart realizations are inputs to this reduction.
