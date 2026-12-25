# Proof of the retained line comparison

`starRetainedLine` proves `StarRetainedLineStatement` of the module
`Langlands.Endoscopy.CoTempered.StarRetainedLine`, with the same hypotheses
and universe parameters. The statement is an internal compatibility for the
smaller presentations used for descent in §§7.4–7.5 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3). It compares two
readings of one GL block of the packet table. One reading uses the
catalog's tensor representatives. The other uses the factors of the marked
case.

## Reduction to one multiset identity

Let `c` be the marked packet case and `A` the common field. Let `X` be a
standard row on a presentation `q` with `q.gl j = c.pres.gl c.T.j`. By the
injectivity hypothesis it suffices to show
`matrixConstituents (A.E.weil X.ρ) = matrixConstituents (A.E.weil c.mark.ρ)`.
The field `X.marked` of `StarStandardRow` rewrites the left side as the
constituents of `wdWeil (artinNorm A.P.F A.P.E) (A.M.first (q.gl j))`. This
is the first tensor factor of the catalog block restricted to the graph of
the norm diagonal. By the equality of GL blocks this is the same block
`c.pres.gl c.T.j`. The private lemma `marked` proves the remaining identity.

## Identifying the fields

The hypothesis `A.domain R c.mark` (`StarCommonField.domain`) gives two
facts. First, `c.X.D.factors.place c.T.base = A.P`. Second,
`c.mark.ordinary.weil` agrees with the segment representatives `A.E.weil`.
After substituting both, the field of the marked factors is the field of
the common place, and `StarOrdinary.marked` reads
`matrixConstituents (A.E.weil c.mark.ρ) = matrixConstituents c.X.D.factors.ρ`.
So it remains to compare the norm graph restriction of the catalog first
factor with the distinguished Weil representation `ρ` of the factors.

## The two tensor trace calculations

Fix `w` in the Weil group and let `d` be its norm diagonal
`(artinNorm F E).diagonal w`, the diagonal matrix with entries
$\|w\|^{1/2}$ and $\|w\|^{-1/2}$, where $\|w\|$ is the norm of
`artinNorm F E`. Evaluate at `((w,d),1)`. On the
second special linear factor the symmetric power is the identity, since
`arthurEntry_one_eq` gives `Matrix.of (arthurEntry n 1) = 1`. The private
lemma `copies` says that if a matrix of size $a b$ has, in the product basis
`finProdFinEquiv`, every diagonal entry at $(i,j)$ equal to the $i$-th
diagonal entry of an $a \times a$ matrix $Z$, then its trace is
$b \cdot \operatorname{tr} Z$.

- *Catalog block.* The private lemma `firstTrace` applies `copies` to the
  tensor formula `StarFieldModels.tensor` (a `GlobalGL.TensorFormula`). Let
  $n$ be the Arthur length `B.C.arthurDim (c.pres.gl c.T.j)`. Then
  $$\operatorname{tr} M.\mathrm{rep}((w,d),1) = n \cdot
  \operatorname{tr} M.\mathrm{first}(w,d).$$
- *Marked factors.* The private lemma `starTrace` uses the Deligne length
  `a = 1` (the field `StarCaseData.gl` of the case data). Then
  `StarFactors.deligne` and `copies` give
  $\operatorname{tr}\delta(w,d) = \operatorname{tr}\rho(w)$, because
  $\mathrm{Sym}^0$ is trivial. Next `firstTrace` applied to
  `StarFactors.arthur` gives
  $$\operatorname{tr} \mathrm{gl}((w,d),1) = b \cdot \operatorname{tr}\rho(w),$$
  where $b$ is the Arthur length of the factors.

The two left sides agree. Choose `z` with `T.field.move z = w`. The field
`StarFieldModels.agrees` and `StarCoordinates.agrees` both send `z` to
`base (ground z)`. So the block model identification `M.models.weil` also
sends `z` to `w`. Then `BlockModels.trace` writes the catalog trace as the
trace of the packet table block at `((z,d),1)`. The field `StarKeyData.gl`
equates this with the trace of the factors' GL representation at
`((w,d),1)`. The field `StarKeyData.adim` gives $n = b$. Since $b > 0$,
cancelling gives
$$\operatorname{tr} \mathrm{wdWeil}(M.\mathrm{first})(w) =
\operatorname{tr} M.\mathrm{first}(w,d) = \operatorname{tr}\rho(w)$$
for every `w`.

## Weil trace separation

The private lemma `compare` turns this trace identity into equality of
`matrixConstituents`. The norm graph restriction is continuous by
`wdWeil_matrixContinuous`. The representation $\rho$ is continuous because
`matrixConstituents ρ` is the singleton `{c.blocks.basis c.X.block}`
(`StarCaseRealization.gl`), and `matrixConstituents` is zero on a
discontinuous matrix representation. For the two continuous objects
`weilExactTrace_coefficients` identifies the exact trace of their
coefficient functions with their characters. The difference of the
coefficient functions therefore has vanishing trace everywhere, and
`weilExactTrace_separates` makes it zero. Since `weilConstituents_count`
reads multiplicities from the coefficient functions, the constituent
multisets agree. This finishes `marked` and the theorem.
