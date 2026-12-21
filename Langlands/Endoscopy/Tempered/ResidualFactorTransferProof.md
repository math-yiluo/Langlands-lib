# A single connected test for a residual ECR2 match

`Langlands.Endoscopy.Tempered.residualFactorTransfer` proves
[`ResidualFactorTransferStatement`](ResidualFactorTransferStatement.md).
The construction uses the supplied `ResidualMatch` and the hypothesis on the
linear functionals. It requires neither existence of matches for other tests
nor an endoscopic character identity.

## Combining the matched tests

Write $E$ for the endoscopic datum and $L,R$ for its ordered groups.
The witness to `ResidualMatch` expresses the translated test `cosetTest` as
$\sum_k c_k\varphi_k$. Each supported $\varphi_k$ matches a sum indexed by
$j\in\operatorname{Fin}(m_k)$ of pairs $y_{kj}$ of connected tests. For a
pair $b=(b_+,b_-)$, the full tests underlying its entries already vanish
off the respective identity components. Form the Schwartz–Bruhat functions

$$
p(b)=b_+\otimes b_-,\qquad q_k=\sum_j p(y_{kj}),\qquad T=\sum_k c_k q_k
$$

on $L\times R$. By `Submodule.coe_sum`, the function underlying $q_k$ is
exactly the sum of functions in `ECR.Parabolic.MatchesSum`. Thus the matching
hypothesis gives $F_\gamma(\varphi_k)=G_\gamma(q_k)$ for every $\gamma$.
This step uses matching for the whole sum and needs no matching relation for
its individual summands.

Outside $U=L^\circ\times R^\circ$, at least one entry of each tensor
vanishes. Evaluating the finite sums pointwise gives $T=0$ off $U$.
Choose $h=$ `pairRestriction L R δ T`, the pullback of $T|_U$ along
$\delta:Z\to U$. Since $U$ is closed and open, restriction and extension
by zero give Schwartz–Bruhat tests. By `pairExtension_restriction`,
`pairExtension L R δ h` equals $T$. Linearity now gives
$F_\gamma(\mathrm{cosetTest})=\sum_k c_k G_\gamma(q_k)=G_\gamma(T)$
for this same $h$ and every $\gamma$.

## The two packet factors

Let $S$ be the tensor of the two `packetAtZero` distributions.
`Distribution.tensor_apply_tensor` evaluates $S(p(b))$ as the product of
the packet evaluations. Applying `packetAtZero_apply` on each side gives
exactly `E.value b`. Each `connectedValue` sums over its own packet
occurrences with the pairing at the class of $0+s_\psi$ for that parameter.
The two sums retain the respective factors $[L:L^\circ]^{-1}$ and
$[R:R^\circ]^{-1}$. These are the normalizations in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.6 (ECR2), p. 22, with the connected-test convention
of Remark D.2.2, p. 182.

Linearity yields $S(T)=\sum_k c_k\sum_j E.\mathrm{value}(y_{kj})=z$ by
the last equality in `ResidualMatch`. Both finite-sum arguments include
the empty sum, so the proof uses no lower bound on either size.
