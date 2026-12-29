# Ordered transfer of the signed Jacquet expansion

`orderedAubert` proves `OrderedAubertStatement` by applying
`PacketTable.Transfers.OrderedCuts.endoscopicAubert` separately at each
representative. The latter works at a single key with a duality `J` equal
to the model duality and a family of cuts satisfying `Inputs`. Once those
data are given, the calculation needs neither a bound on the degree nor
co-temperedness. Both hypotheses remain in `OrderedAubertStatement`.

The calculation follows B. Xu, *On Mœglin’s parametrization of Arthur packets
for p-adic quasisplit Sp(N) and SO(N)*, Appendix A, pp. 946–948,
(A.1)–(A.3) and Proposition A.1 (`xu-2017-moeglin-parametrization-pdf`,
SHA-256 `ae83c6a545a4bceb9c4a75878b5da1822904ee7c2c051c92d40be94bdf749c7b`).
Here transfer is tested on supported matching pairs, and the endoscopic
parabolics are indexed by ordered pairs.

## Evaluation on a matching pair

Fix virtual characters $v,v_+,v_-$ satisfying `SpectralPair`. Let $f$ be
supported on the selected component and match a pair of tests, written
$t_+,t_-$ after transport by `atKey`. Each transported test is connected,
so it satisfies the support condition at zero since zero belongs to the
plus subgroup. Apply `componentExpansion` with
`LocalGroup.inductionCharacter` to the three model identities. This
expresses each value of `J.realize` as a signed sum of Jacquet characters
on normalized constant terms.

For an ambient parabolic $p$, `PreservesSupport` allows evaluation of the
unsigned sum from `orderedJacquet` on the constant term $f_p$. This
comparison uses `Realizes`, `SmoothTransfer` and `Lifts`. For each Weyl
class $z$ in the sum, `orderedInduction` uses `Realizes`,
`PreservesSupport` and `Descent` to evaluate the transferred distribution
on $f_p$. For target $j(p,z)=(q,r)$ the result is
\[
 b(q,r)=(J_q^+(v_+)\otimes J_r^-(v_-))
        \big((t_+)_q\otimes(t_-)_r\big),
\]
where $J_q^+$ and $J_r^-$ denote the two Levi character maps `Cuts.levi`.
The value thus depends only on the target pair, even when several classes
have that target.

## Summing the signs

Use `ambientRank` to identify the ambient exponents $a_p$. The equivalence
in `LeviSubdivision.leviSign` turns the supplied coefficient counts
`rows.Signs` into `rows.Weighted`. Applying it to $b$ and using
`endoscopicRank` gives
\[
 \sum_p (-1)^{a_p}\sum_z b(j(p,z))
 = \sum_{q,r}(-1)^{a_q^+ + a_r^-}b(q,r).
\]
By `Distribution.tensor_apply_tensor`, $b(q,r)$ is the product of the two
Levi values. Splitting the power with `pow_add` and distributing the two
finite sums gives the product of the positive and negative expansions, in
that order. This proves `EndoscopicAubert` for every virtual triple in the
transfer relation. The model identities, Weyl counts and geometric inputs
remain hypotheses on the cuts.
