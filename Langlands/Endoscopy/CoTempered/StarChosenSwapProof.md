# Choosing the inducing and ambient Jacquet comparisons together

`starChosenSwap` proves [StarChosenSwapStatement](StarChosenSwap.md). The
proof combines the five assumed statements. Its only construction of its own
rebuilds the `JacquetSwap` returned by `StarSwapStatement` with a common
embedding of labels that serves for both Aubert rows.

## One embedding for both rows

`StarAmbientWeightsStatement`, applied to the assumed
`StarAubertWeightsStatement`, gives an embedding
$b : W \hookrightarrow I.\mathrm{Class}$. The inputs are the bases `A` of
the ambient row `X` and `F` of the inducing row `Y`, the trace catalog, the
two `StarReadsBases` hypotheses, the given embedding and the agreement of `A`
and `F` on retained blocks. The embedding satisfies

$$
b(\ell_j) = F.\mathrm{base}(j), \qquad b(a_j) = A.\mathrm{base}(j),
$$

where $\ell_j$ is `c.blocks.label j` for a block $j$ of the residual
parameter and $a_j$ is `c.ambientName j` for a block $j$ of the key.
The fields `fixed` and `middle` of the `AubertRow.Bases` structure `F` give
two identities after rewriting with the first equation. First,
`I.dual` fixes $b(\ell_j)$. Second, the middle of the weight string
`Y.weights j` is $\{b(\ell_j)\}$ whenever block $j$ has odd Arthur dimension.

## The inducing comparison

`StarExchangeLabelsStatement` is applied at the residual key with the block
permutation $\sigma$. It uses the presentations of the residual parameter
and of `Y.swap.original`, the hypothesis `ExchangesAt` at the residual key,
`SwapComponent σ Y.swap`, the linear independence of the block traces there
and the tempered labels of `Y.swap.original`. It gives a `StarExchange` for
`Y.swap`. The proof does not use the accompanying equality of its
permutation with $\sigma$.

`StarSwapStatement` takes the row `Y`, its assignment to `U`, this exchange,
the embedding $b$ and the two identities above. It gives a `JacquetSwap`
$D_0$ with `D₀.I = I`, `HEq D₀.row Y` and `D₀.dual = U`. It also gives three
facts about the tempered occurrence `D₀.occ`. Its key is `Y.swap.original`
and its group is the inducing group. The model at the dual of its label is
heterogeneously equal to the inducing model `c.X.D.π₀`.

`StarSwapStatement` does not say that the embedding `D₀.basis` is $b$. The
ambient step below needs the comparison's embedding to agree with the ambient
bases. The proof therefore destructures $D_0$ and substitutes the
infinitesimal data, the row and the duality using the returned equalities.
The row equality is heterogeneous; once the infinitesimal data are
identified, `eq_of_heq` makes it an ordinary equality. The new comparison
`D` keeps the assignment of $D_0$. It also keeps the vanishing bad part, the
index equivalence and the label and generator identities. Its embedding is
$b$, with the two identities of the previous section. `JacquetSwap.occ` is
built from the row, the assignment and the bad part only. Hence `D.occ` is
definitionally `D₀.occ`, and the three occurrence facts for $D_0$ hold for
`D` unchanged. This proves the first six conjuncts of the conclusion; the
first three hold by reflexivity.

## The ambient comparison at good parity

Assume that the inserted block has good type at the key `c.key`. The fields
`fixed` and `middle` of `A` give two identities for
$b(a_j)$, which is `D.basis (c.ambientName j)`, after rewriting with the
second equation for $b$. First, `I.dual` fixes $b(a_j)$. Second, the middle
of `X.weights j` is $\{b(a_j)\}$ whenever block $j$ has odd Arthur dimension.

The fields of a `SwapTraceCatalog` for `X.swap` come from three sources.
The permutation is $\sigma$. The fields `trace` and `good` come from
`ExchangesAt` at `c.key`. The field `component` is `SwapComponent σ X.swap`.

The second conjunct of `JacquetTraceRowsStatement` is applied to `c`, `T`
and `D`. Its remaining inputs are the good type, the trace catalog, the
presentations and the row `X` with its assignment to `U`, which is `D.dual`.
The others are the linear independence at the key, the catalog above and the
tempered labels of `X.swap.original`. The two identities for $b(a_j)$ and
the injectivity of the tempered pairing of `X.swap.original` at good parity
complete the list. The result is a `JacquetAmbient c T D` with row `X`,
which gives the required heterogeneous equality.
