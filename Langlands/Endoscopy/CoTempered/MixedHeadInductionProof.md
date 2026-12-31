# Determinant twists in the mixed comparison

`mixedHeadInduction` proves [`MixedHeadInductionStatement`](MixedHeadInduction.md).
It constructs the comparison between the standard characters induced from the
tempered base $x$ and the diagonal characters at $z$, both evaluated on the
mixed group at $y$. This is a step in the transfer calculation at the start
of the proof of AGIKMS Lemma 7.6.1. The multiplicity and disjointness
conclusions of that lemma require further arguments.

## The two commutations

When the mixed group has even orthogonal kind, `InductionData.actions`
supplies `Determinant` at all three keys. Each key either has a twist acting
on its packet or has connected kind and zero determinant on the parameter
coordinates. In the latter case `trivial_action` uses the identity on both
irreducibles and packet occurrences. The pairing rule holds because the
coordinate determinant vanishes. The trace rule on the identity component
has sign $1$. A test $f$ supported on the other component vanishes pointwise,
so applying additivity to $f=f+f$ gives $\Theta_\pi(f)=0$.

For source and target determinant twists $s,t$ and a map $V$ from irreducibles
to formal characters, commutation means
$$
V(s\pi)=t_*V(\pi),
$$
where $t_*$ permutes irreducible labels. Both arguments use
[`PacketTable.splitComponentTests`](../Classification/LocalAubertReference.md)
to split tests at $y$ and [`localIndependence`](../Classification/LocalIndependenceProof.md)
to distinguish irreducible characters there.

* For $V=F.\mathrm{character}$, the proof applies
  [`Induction.det_commutes`](../Classification/ResidualTwists.md) to the
  given induction formula. On a test supported on component $d$, every
  residual test in the constant term is supported on $d$ by
  `Induction.component`. Twisting the residual label therefore multiplies
  every term of `Induction.trace` by the same sign $(-1)^d$ as twisting the
  target character. Splitting an arbitrary test and using independence gives
  the formal equality.
* For the diagonal map, `diagonal_twist` first identifies the groups at $z$
  and $y$ using `InductionData.same`. The two packet actions may have supplied
  separate twists. On each component the traces of $s\pi$ and $t\pi$ both
  equal $(-1)^d\Theta_\pi$ there. Hence their characters agree on every
  test. Independence implies $s\pi=t\pi$, which gives commutation for the
  singleton formal character of coefficient one.

## Recovering the coordinates

These constructions give both `TwistComparison` inputs required in the even
orthogonal case. The proof applies the assumed
[`MixedHeadDescentStatement`](MixedHeadDescent.md) with the transfer and
kernel hypotheses, the map laws, the presentations, temperedness and ECR2
at $x,z$, and the principal relations and test descent in `InductionData`.
This gives `MixedHead.Comparison` with the prescribed erasure, correction and
generator. Rewriting by the erasure equality, `Maps.Laws.old` and
`Maps.Laws.drop` show that erasure preserves the base generators and kills
the added generator. These are the last two fields of `Maps.Records`.

The source for the application is Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, `agikms-2410-13504-v3-pdf`, §7.6, Lemma 7.6.1, pp. 133–135,
especially the standard module identity on pp. 133–134. The PDF SHA-256 is
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
