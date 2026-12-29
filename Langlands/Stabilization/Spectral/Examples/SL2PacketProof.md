# Proof of the SL₂ packet formula

`sl2Packet` proves [`SL2PacketStatement`](SL2Packet.md). Fix the labels
$(\nu,c^V)$ and write $m_i$ for the coefficient `S.part m V ν c i`,
$n_i$ for the principal stable transfer there and $\chi_i$ for the product
`X.pairing i` of the local characters. Put $b=d/|C|$. The proof shows that
$m_i$ differs from the character average by exactly $n_i-b$. One member
with known coefficient then determines the stable term on the packet.

## Weights and signed rows

For every displayed datum other than the principal one,
`TorusCoordinates.weight` transports the determinant, automorphism
component order, ratio of the two kernel orders and centre factor in
`mwCoefficient` to the standard quadratic torus datum.
[`sl2Coefficient`](../../Coefficient/SL2CoefficientProof.md) gives
$1/4$ in these coordinates. Casting to $\mathbb C$ gives the weight
in `AdelicEndoscopicFamily.atPair`.

`SignedRows.sum` extends the row by zero on source label pairs that do
not map to $(\nu,c^V)$. The support lies in the supplied finite set $U$,
so `Summable.tsum_prod` identifies the iterated sum in `transferredPart`
with a sum over pairs. Restricting to $U$ and factoring out the common
sign gives the unsigned count times that sign.

## Completing the character sum

Apply `E.SpectralIdentity m` at the given level, using `ram ⊆ V`.
For a packet member $i$, `X.others` gives the empty signed row outside
the image of `X.data`. Since `X.data` embeds $C$ into the displayed
data, the remaining sum can be indexed by $C$. At $x\ne 1$ the supplied
count is $2d$ for $|C|=2$ and $d$ for $|C|=4$. Multiplication by $1/4$
gives $b\chi_i(x)$ in either case. For $|C|=1$ there is no such $x$.
The principal weight is one, so adding $b=b\chi_i(1)$ gives

$$
m_i+b=n_i+b\sum_{x\in C}\chi_i(x).
$$

At the normalized member $k$, the hypotheses $m_k=d$ and $\chi_k=1$
reduce this to $d+b=n_k+d$. Thus $n_k=b$, and `X.stable` gives $n_i=b$
for every member. Cancellation yields

$$
m_i=\frac{d}{|C|}\sum_{x\in C}\chi_i(x).
$$

For the trivial character this is $d$. Otherwise `character_sum` chooses
$y$ with $\chi_i(y)\ne 1$. Reindexing by $x\mapsto yx$ shows that
multiplication by $\chi_i(y)$ fixes the sum, forcing it to vanish.

The identity at the two labels and the packet data, including transfer
counts and the normalized member, are hypotheses. The result concerns
the discrete coefficient at these labels. Its interpretation as an
ordinary multiplicity requires that this coefficient count occurrences.

## Sources

- Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II,
  X.8.1 (2), p. 1241, for the spectral identity at the two labels
  (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
- Labesse–Langlands, *L-indistinguishability for SL(2)*, §6,
  Propositions 6.7 and 6.8, pp. 774–775, for the two counts and formulas,
  and p. 779 for the product pairing and component group sum
  (`labesse-langlands-1979-l-indistinguishability-sl2`, SHA-256
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`).
