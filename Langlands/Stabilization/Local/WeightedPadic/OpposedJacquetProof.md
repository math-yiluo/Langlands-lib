# Separating tempered traces by comparing two Jacquet restrictions

`opposedReduction` proves `OpposedReduction`. The two Jacquet comparisons,
tempered trace criterion, twisted density and graded Mackey formula are
hypotheses of this implication. The proof uses the dimension filtration of
`TraceImageDescent` and the simultaneous test maps of `Graded.withRealization`.

## Removing the contracting summand

Let $W$ be the space of tests on a Levi source $N$ annihilating `proper N`.
By `stability`, left translation by a central element $z$ preserves $W$. The
restriction of distributions to $W$ intertwines the transposes of translation
on the two test spaces. It therefore sends each generalized eigenspace into
the generalized eigenspace at the same eigenvalue. On $W$ the sums of these
spaces for $|c|<1$ and $|c|\geq 1$ have zero intersection by independence of
generalized eigenspaces.

The tempered span lies in the second sum even before restriction. Indeed,
`irreducibleSpan` reduces this to an irreducible tempered pair. Its unitary
central character acts by scalars, so the twisted distribution is an
eigenvector or zero. Thus if $t+d$ and $y$ agree on $W$, where $t$ belongs
to the tempered span, $d$ is contracting and $y$ is noncontracting, then
$d|_W=(y-t)|_W=0$. This is `discard_contracting`.

## Comparing the lifts

Suppose a tempered trace combination $x$ vanishes on the tests annihilating
`below M (n + 1)`. For a restricting chart of dimension $n$ and a linear lift
$L$ of tests realizing the scaled Jacquet trace, take the second chart and
central point from `OpposedExponents`. Use `linearRealization` for its lift $K$
with the same scale. On a cuspidal test $g$, `LeadingComparison` and the two
transfer identities give zero for every generator of `below M (n + 1)` on
$Lg-Kg$. Indeed the difference of Jacquet traces lies in `Graded.lower`, which
$g$ annihilates by `kills_lower`. Hence $x(Lg)=x(Kg)$. Applying the given
spectral bounds first on irreducibles and then by linearity, the preceding
argument gives a tempered trace combination $y$ with $x(Lg)=y(g)$ on $W$.

## Descent

Apply this construction to each of the finitely many lifts $L_i$ in
`withRealization` and denote the corresponding constant terms by $C_i$.
Subtract $\sum_i y_i\circ C_i$ from $x$. Each term belongs to `proper M`
by the induction trace formula and to `tempered M` by `TraceCriterion.induction`.
For a test $f$ killing `below M n`, `inductionRestriction` makes each $C_i f$
cuspidal. The simultaneous identities on the layer give that
$f-\sum_i L_i(C_i f)$ kills `below M (n + 1)`. Evaluating $x$ shows that the
residual trace vanishes on $f$. Induction on $n$ finishes the argument, since
at bound zero every test qualifies.

Finally, each generator of the requested trace span is the trace of a tempered
imaginary twist. Apply descent at the ambient dimension and use `stability`
for both closure properties of the full annihilator.
