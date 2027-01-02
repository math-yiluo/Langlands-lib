# Recursive alignment of ordinary tests and twisted transfers

`Langlands.Stabilization.Global.heckeAlignment` proves
[`HeckeAlignmentStatement`](HeckeAlignment.md). The key point is that a
source chart gives two facts about the **same** ordinary test. Its stable
orbital values come from the source class, and its spectral evaluation
records the given source representative with its stable coefficients.

## Ordinary charts

Fix a linked family `P` and a quasisplit site $i$. Write $Q$ for its chart.
For each test $\varphi$, the witness $\varphi$ itself proves that $Q$ reads
`Q.read φ` and `Q.evaluation φ` together. `Linked.aligned` turns this
witness into recursive alignment. Its induction on rank uses the individual
links for the active proper classes at each step. With `D.Inputs`,
`Linked.stable` gives `Q.StableValues φ`. Thus each residual at $t\geq 0$
is the corresponding spectral piece, the total evaluation equals the stable
discrete distribution on $\varphi$, and the residuals sum to this value.

## A given twisted match

Fix a datum $j$ and write $M$ for `(B.source j).tests`. Let $f$ and
$\varphi$ have the same underlying function, and let $g$ match $\varphi$
at any level $V$. Write $a$ for the transfer of `M.ordinary φ` under the
original rows and $b$ for the class of `M.stable g` in the target orbital
quotient. Applying `M.inputs.matches_iff` to the adelic match gives $b=a$.

The source chart supplies a linear map $L$ on this quotient. Its source
clause applied to $g$ gives an ordinary test $y$ at `R.site j` reading
`sourceTest B j g`. The ambient and source clauses now give
$$
  \operatorname{orbital}_j(f) = L(a) = L(b) = \operatorname{stable}(y).
$$
This is `(R.M j).Matches f y`. Applying `Linked.aligned` to the reading
of $y$ proves the other half of `R.Transfers` for the given $g$.

For scalars equal to one at every finite place outside `M.bad`,
`Twisted.orbitalCharts_of_linked` uses `B.Inputs N` and the source chart
to give `R.OrbitalCharts j e`. For each ambient test, that lemma takes a
matching representative and uses `HeckeNormalization.class_of_match` to
identify its class with the transfer under any `Valid` rescaling. This
preserves the ambient equation for $L$. The assertion quantifies over valid
rescalings and does not require their existence from the support condition.

## The sum for the source test

Assume `D.Inputs`. Apply the first part of
[`heckeOrdinarySum`](HeckeOrdinarySumProof.md) to the alignment just
obtained for $y$. The proof supplies `heckeComponent`, `heckeProper` and
`heckeDictionary`. It fills `HeckeRegroup.Laws` with `heckeRegroup`,
`heckeSize`, `adelicUnitSum`, `adelicLevelSum` for both level clauses,
`adelicTransferRealization` and `adelicDiscreteDecomposition`.

For $E$ equal to `sourceTest B j g`, this gives the residual of $y$ at
every $t\geq 0$ as `E.atSize t` and a `HasSum` over the nonnegative real
radii with value `E.total`. By the definitions of `sourceTest` and
`Evaluation.total`, the latter is exactly
`(B.source j).spectrum.trace (B.source j).stable g`. The matching test
$y$ therefore works simultaneously for every radius and for the sum.
