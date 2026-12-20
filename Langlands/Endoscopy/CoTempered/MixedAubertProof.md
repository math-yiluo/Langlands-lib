# Transporting the two induction conditions by Aubert duality

`Langlands.Endoscopy.CoTempered.mixedAubert` proves
[`MixedAubertStatement`](MixedAubert.md). The paragraph immediately before
AGIKMS Lemma 7.6.1 uses that lemma together with Aubert duality to obtain
the two induction hypotheses of Lemma 1.10.2. See Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, pp. 31 and 133,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The proof below spells out the transport for the signed character identity
in `MixedAubert.Comparison`. That identity, the embeddings and residual
support inclusion, the mixed induction inputs and character independence
on the target group are hypotheses.

## Induction on the side with a tempered GL block

Apply [`mixedInduction`](MixedInductionProof.md) to `MixedAubert.counts q H`.
Its last two conclusions give multiplicity one within an induction and
disjointness between inductions from distinct classes in the support.
`restrict_counts` passes these conclusions to `H`. An occurrence witnessing
support still witnesses it after forgetting admissibility. At an admissible
class, attach its admissibility proof to each marked summand. Equality of
the resulting dependent pairs implies equality of the marked summands,
and distinct inducing classes remain distinct upon forgetting their proofs.

## Recovering unsigned counts

Fix an inducing class $a$ in the residual support of $p$. Write $J_0$ and
$J$ for the residual and ambient embeddings. Set $n_b=N(a,b)$ and
$h_d=H(J_0(a),d)$ for the labels of the marked summands. With $[z]$ denoting
the basis vector at a target class $z$, `MixedAubert.Comparison.summands_eq`
first proves the formal identity

$$
\sum_b \epsilon(n_b)[J(n_b)] = \sum_d \delta(a)[h_d].
$$

Indeed, [`Spectrum.realize`](../ECR/FormalCharacters.md) takes each basis
vector to its irreducible character. On every test the two images agree by
`commute`, and `realize_injective` applies by character independence.

For a fixed $z$, `norm_coefficient` filters the indices by equality of
their labels to $z$. The empty fibre gives zero. On a nonempty fibre all
weights agree with the weight of any chosen index in it. On the left this
uses injectivity of $J$, since $J(n_b)=J(n_{b'})$ implies $n_b=n_{b'}$.
On the right the weight is already constant. Each weight squares to one,
so the norm of the coefficient is exactly the cardinality of the fibre.
Thus every $z$ has equal counts on both sides. Multiset extensionality gives
$\{J(n_b)\}_b=\{h_d\}_d$, with multiplicities. This argument works before
using either induction condition.

## Pulling back the conditions

The class $J_0(a)$ belongs to the target residual support. Its induction
has no repeated label, so the multiset equality excludes repetitions among
the $J(n_b)$ and hence among the $n_b$. For disjointness, a common label
in two original inductions would map to a label occurring in both target
inductions. Distinct inducing classes have distinct images under $J_0$,
contradicting disjointness for `H`. Repeated occurrences of the same
inducing class in a packet are allowed throughout.
