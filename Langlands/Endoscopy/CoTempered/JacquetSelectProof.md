# Selecting a summand at a prescribed tempered member

`jacquetSelect` proves [`JacquetSelectStatement`](JacquetSelect.md). Fix the
inducing packet occurrence $d$ and a tempered packet occurrence $c$ with
label $\tau$. The proof selects a summand $s$ over $d$ and constructs its
`StarMarked` data. Among the summands over $d$, exactly $s$ embeds into the
opposite induction for the enlarged multisegment and this $\tau$. Uniqueness
is relative to $\tau$.

## Retaining the tempered member

The two standard modules in the comparison of AGIKMS §§7.4–7.5 use a common
$\tau$. On p. 130 the paper starts with the smaller summand and matches its
$\tau$ on the other side. The Lean statement takes the original realization
`H` and selects a summand on the smaller side. It assumes that the inducing
standard modules have the same tempered tail $\tau_0$, including its group,
and that the cuspidal label $\rho$ and the two GL lengths $a,b$ agree.

The proof writes `HNTTempered` as a predicate of the pair $(K_0,\tau_0)$
and the residual packet member. Rewriting both arguments and the GL data
transports `H.tempered` to the given occurrence $c$. For even $b$ this
retains $\tau=\tau_0$. For odd $b$ it retains the embedding
$\tau\hookrightarrow\Delta([-\alpha,\alpha]_\rho)\rtimes\tau_0$ with
$a=2\alpha+1$. Thus even if the central induction has two constituents,
the proof uses the one already specified.

## Selecting and marking the summand

Apply `ExistenceInputs.tadic` to the standard module of the inducing class
at $d$ and the transported admissibility proof. This hypothesis gives a
summand $s$ satisfying `Embeds` and equality of any two summands satisfying
it for the same $\tau$. These give both directions of the final equivalence.
`Positive.hnt` gives positivity of the enlarged multisegment, so the
hypothesis `ExistenceInputs.ag` supplies the standard module of $s$, with
segments ordered by non-increasing midpoint and the required irreducible head.

For $y=\langle d,s\rangle$, `N.preserves` identifies the class of $s$ with
the label at `N.matchOcc y`. In `jacquetSelectedMaps`, let $f,g$ be the
inclusion and projection from the splitting and $E$ the equivalence
`R.blockInd` with the binary induction. The maps $Ef$ and $gE^{-1}$
still compose to the identity on the summand. Smoothness of the external
tensor products supplies both induced models. `jacquetSelectedDim` computes
the dimension of the ambient generator, when present, from the inserted GL
block and its two dimensions.

The construction of `StarData` and `StarKeyData` uses the prescribed
occurrence and generator from `StarTempered`. The original identifications
give the residual and generator equalities. `StarOrdinary` keeps the
inducing tail, Weil labels and segment assignment of `StarSource`. For
`StarInductionModels.hnt`, any other description of the same enlarged
multisegment changes only the proof that the chosen segment list enumerates
it. The order and induced model therefore work unchanged for that description.

The embedding criteria and the common tail are inputs here. The source is
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*,
[arXiv 2410.13504v3](https://arxiv.org/abs/2410.13504v3), Definition 6.4.1
and the proof of Lemma 6.4.2 on pp. 109–110, with the matching of $\tau$ on
pp. 130 and 132. The PDF `agikms-2410-13504-v3-pdf` has SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
