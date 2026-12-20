# Highly non-tempered summands of a maximal induction

`highlyNonTemperedExistence` proves `HighlyNonTemperedExistenceStatement`
from [HighlyNonTempered](HighlyNonTempered.md). It follows Definition 6.4.1
and Lemma 6.4.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §6.4, pp. 109–110. The four representation-theoretic
inputs remain hypotheses in `ExistenceInputs`.

## Existence over a residual class

Fix a residual class `c` with standard module
$I(\mathfrak m_0)\rtimes\tau_0$. The lemma `exists_highlyNonTempered_of_inputs`
uses the multisegment $\mathfrak m$ given by `m₀.hnt ρ a b`. This adds to
$\mathfrak m_0$ two copies of each translate of $[-\alpha,\alpha]_\rho$
with center $\beta,\beta-1,\ldots,\kappa$, where $a=2\alpha+1$ and
$b=2\beta+1$. All midpoints are positive by `HalfMultisegment.Positive.hnt`
applied to the positivity in the given standard module.

Choose a tempered representation allowed by `HNTTempered`. For even $b$,
$\kappa=1/2$ and $\tau_0$ itself is allowed. For odd $b$, $\kappa=1$ and
`central` supplies a tempered $\tau$ embedding into
$\Delta([-\alpha,\alpha]_\rho)\rtimes\tau_0$. In either case `tadic` gives
a marked summand whose label embeds into the induction formed from the
opposite multisegment over $\tau$. By `ag`, this embedding, positivity and
temperedness identify $I(\mathfrak m)\rtimes\tau$ as the standard module
of the label. This proves the required highly non-tempered property.

## Counting marked summands

Let $H$ be the set of highly non-tempered indices in `N.Summand c.val` and
$T$ the set of allowed pairs $(K',\tau)$ of a group and a tempered class.
For each $s\in H$, its standard module supplies a pair in $T$, and `sub`
produces the corresponding embedding. Choose one such pair $f(s)$ for
each $s$. If $f(s_1)=f(s_2)$, both embeddings have the same tempered data.
The uniqueness clause of `tadic` gives $s_1=s_2$ as indices. Thus the
injection counts summands with multiplicity, even when distinct indices
could have the same label.

`Function.Embedding.encard_le` gives $|H|\le |T|$ in `Set.encard`. For
even $b$ every allowed pair equals $(K_0,\tau_0)$, so $|H|\le 1$.
`Set.encard_le_one_iff` converts this bound into uniqueness. For odd $b$,
`central` gives $|T|\le 2$. Hence $|H|\le 2$ in both cases.

## Split inclusion at the inducing occurrence

For the given one-block presentation and residual packet occurrence `j`,
take `c := (B.packet p.residual).toSupport j`. Its underlying class is the
label of `j`, so the preceding lemma applies directly. The proof keeps the
same index $s$ over `j` and uses the splitting of `R.ind p c` at `c`.
Its inclusion `inc s` and projection `proj s` are intertwining maps, and
`retract s` states that projecting after including fixes each vector.
This gives the split inclusion while preserving both counting conclusions.
