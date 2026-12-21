# Descent through a gap in the tempered parameter

`mixedGap` proves [MixedGapStatement](MixedGap.md). It isolates a calculation
motivated by the string of Jacquet coefficients in the proof of AGIKMS,
arXiv:2410.13504v3, Lemma 7.1.3, p. 122, invoked in the proof of Lemma 7.6.2,
p. 136. The one-step identities and packet data are hypotheses in
`MixedGap.Steps`.

Write $[z]$ for `atom z`, using `X.code` for tempered labels. Let $F_e$
denote the first Jacquet operator at length $e$ on the line $b$. Apply the
divided derivatives $Q_e$ in descending order at $n,n-2,\ldots,d+2$.
The product $P$ has $(n-d)/2$ steps by parity and is the identity when $n=d$.

## Shortening the induction

If $F_e[z]=0$, the centered-segment formula `PairDerivative.top` at order
zero on the inducing class gives
$$
2Q_e G_e[z] = F_e^2 G_e[z] = 2G_{e-2}[z].
$$
Cancelling two coefficientwise in $\mathbb N$ shows that the divided
operator shortens the segment. Iterating for the base $\sigma$ and mixed
head $T$ gives $P G_n[z]=G_d[z]$ for both labels. Commuting $F_e$ past
the fixed standard module operator $L$ twice and cancelling two again
gives $Q_e L=LQ_e$, hence $PL=LP$.

## Following a tempered constituent

For a tempered constituent $\tau$ of $G_e[\sigma]$, the parameter formula
adds two copies of $(b,e)$ to the base. Since this block was absent, its
multiplicity is exactly two. At this multiplicity `Top.none_iff` identifies
`none` for the full derivative with $F_e^2[\tau]=0$, so $Q_e[\tau]=0$
in that case. For a returned label $j$, `single_eq_some_iff` gives
$F_e^2[\tau]=2![j]$, hence $Q_e[\tau]=[j]$.

The latter label occurs in the shortened induction because
$$
[j]=Q_e[\tau]\le Q_e G_e[\sigma]=G_{e-2}[\sigma].
$$
Indeed, an occurrence gives a coefficientwise lower bound by its atom,
and an additive operator preserves this bound by acting on the remaining
nonnegative summand. Thus `follow` can induct on the number of steps.
It computes $P[\tau]$ as the atom returned by `DerivativeSystem.chain`,
or zero if the chain fails.

For any constituent $\eta$ of $L[\tau]$ at the start of the descent,
$P[\eta]\le PL[\tau]=LP[\tau]$. Survival of $\eta$ therefore forces
the tempered chain to succeed. Only the final test in
`MixedEndpoint.Gap` needs absence of $(b,d)$ in the base. It repeats
the multiplicity-two argument at $d$ to detect vanishing by $F_d^2$,
without applying a further divided derivative.
