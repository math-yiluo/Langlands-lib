# From matched Aubert inclusions to comparison on packet summands

`Langlands.Endoscopy.CoTempered.aubertPairs` proves
[`AubertPairsStatement`](AubertPairs.md). First it constructs the linear
transport of intertwiners. It then produces `ComparesPairs` for the given
splitting from `AubertPair` for every pair of distinct indices over a class.

## Transport through the two squares

Write $q_j$ and $p_j$ for the inclusions of the parts of $Q$ and $P$,
respectively, and $f_H$ for restriction along `M.restrict`. Let $D$ be
`M.D`, let $\iota$ identify the dual of the restricted tempered induction
with the restricted co-tempered induction, and let $\iota_j$ be the
identification on part $j$. For each $j$ in `Bool`,
`AubertModel.Matched.transport` takes the underlying linear map of

$$
T_j(f)=\iota\circ D(f_H)\circ\iota_j^{-1}.
$$

Restriction preserves sums and scalar multiples on the underlying maps.
Additivity and complex linearity of $D$, followed by bilinearity of
composition, give the linearity required by `AubertTransport.onHom`.

The square `m.natural j` gives
$\iota\circ D((q_j)_H)=(p_j)_H\circ\iota_j$. Cancelling $\iota_j$ gives
$T_j(q_j)=p_j$ on the underlying spaces. For the tempered operator $R_t$,
restriction preserves the composite $R_t\circ q_j$. By `dualMap_comp`,

$$
T_j(R_t\circ q_j)
 = (\iota\circ D((R_t)_H)\circ\iota^{-1})\circ T_j(q_j)
 = B\circ p_j,
$$

where the last equality uses `M.transports` on each vector of the summand.
These are the two identities for the transport. The construction works at
the carrier universe of the induction independently of the universe of
the models of the individual packet members.

## The tempered relation and the comparison

Fix a class $c$ and distinct indices $b,b'$ of the splitting `S c`.
Retain the two parts $P$ and their range equalities from `AubertPair`.
On the tempered side the same witness supplies a presentation $q$, one
residual occurrence $d$, a splitting $S_t$ and two indices $k(j)$ over $d$.
Let $z_j$ be the sign at `q.component q.flipAll` of the occurrence matched
to $(d,k(j))$. The one-block hypothesis on $q$, the sign-valued injective
pairing, its restriction in `R.Realizes`, and $k(\mathrm{false})\ne
k(\mathrm{true})$ give $z_{\mathrm{true}}=-z_{\mathrm{false}}$ by
[`oppositeReflectionSigns`](LocalHalvingProof.md).

Apply `R.Acts` for the tempered presentation to the inclusion of $k(j)$ in
$S_t$. The resulting equation holds on the entire range of that inclusion
by `actsBy_of_range`, since every vector there has a preimage. This range
is the specified part of $Q$. Pullback along the group identification by
`pullOperator` leaves the linear operator unchanged. Thus the pulled-back
operator satisfies `TemperedRelation` with the signs $z_j$.

Apply the transport construction to the matched model and
`localAubertComparison` to `R.selfMap p p.flipAll c` with the supplied
ordinary or componentwise data. Together these give `AubertComparison`
for $P$. The original range equalities identify its parts with exactly
the two inclusions in `S c`, as required by `ComparesPairs`.

The argument assumes the matched decompositions and the tempered action.
The original presentation has the one-block hypothesis of the statement.
Only the tempered one-block hypothesis enters the sign calculation.
The componentwise conclusion allows a separate proportionality constant on
each support. The supports need not be the two packet summands.

## Source and scope

This is the comparison step in the proof of Lemma 6.3.2, §6.3, pp. 107–108,
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The tempered operator in that proof acts on the induction from the opposite
parabolic. The ordinary and two-support alternatives come from Proposition
B.3.2 and Corollary B.3.3, pp. 159–161, in the direction explained in
[the comparison statement](AubertComparisonStatement.md). The deduction of
opposite actions on the co-tempered summands from such data is a separate
step in [the reflection test](LocalHalvingProof.md).
