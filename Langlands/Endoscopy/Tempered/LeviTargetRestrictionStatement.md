# Component normalization on the endoscopic Levi

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv 2410.13504v3, uses a full packet sum in §1.10 p. 30 and
tests the identity on tensors in Lemma 6.3.1 pp. 106–107. Compare the
index factors in §1.6 pp. 22–23 and Remark D.2.2 p. 182.
`LeviTargetRestrictionStatement` gives the target calculation for this
comparison. It deals only with distributions and changes of coordinates.

## An ordered pair

`barePacketAtZero` sums the distribution characters over the full packet
occurrences with the pairing at the image of $0+s_ψ$. For two such packets
of indices $t_+$ and $t_-$, scaling the tensor of these sums by
$(t_+ t_-)^{-1}$ gives the tensor of their two `packetAtZero` distributions.
This holds on the full product. In particular it holds on `pairExtension`
of a test on the connected endoscopic factor. The indices are the ones
prescribed by the two group kinds, including a factor of two for each
full even orthogonal group.

## A finite list of factors

Take finite lists of admissible representations $τ_{i,a}$ of locally
profinite second countable groups $Z_i$, with Haar measures $κ_i$ and
complex weights $q_{i,a}$. Put $D_i=\sum_a q_{i,a}\Theta_{τ_{i,a}}$.
`leviTarget` sums over all tuples of indices with the product weights,
using the character of each external tensor with product Haar measure.
On a pure tensor it has value $\prod_i D_i(f_i)$.

Let $δ_i$ identify $Z_i$ homeomorphically with an open subset $U_i$ of
a Hausdorff space $Y_i$. `chartExtension` transports the test to that
subset and extends it by zero. `productOpenChart` and `productExtension`
do this in the product coordinates. Suppose $T$ on $\prod_i Y_i$ has
value $\prod_i F_i(h_i)$ on every pure tensor of full tests. Suppose also
that each $D_i$ agrees with $t_i^{-1} F_i$ on the extended tests. Then on
**every** product test $g$,
$$
 (\prod_i t_i)^{-1}T(\mathrm{productExtension}(g))
 = \sum_a \left(\prod_i q_{i,a_i}\right)\Theta_{\boxtimes_i τ_{i,a_i}}(g).
$$
Here the $t_i$ are natural numbers with inversion in $\mathbb C$.
Component indices are positive in the intended application. The theorem
also allows formal zero factors with Lean's totalized inverse. The
identifications of the individual connected distributions and the
factorization of the full sum are explicit hypotheses. The pure tensor
formula supplies that factorization when the full family itself has the
indicated external tensor form. The theorem imposes no relation between
the product index and the index on the source Levi.
