# Strong genericity for a nonsingleton classical packet

`Langlands.Endoscopy.Generic.classicalStep` proves
[`ClassicalStepStatement`](ClassicalStep.md) at the chosen Whittaker datum
$w$. The proof applies [`component`](ComponentProof.md) to the irreducible
labels of the connected packet, using their distinctness and the packet
size bound. It remains to show, for every component $y\ne 1$, that

$$
\sum_i \mathbf 1_{\operatorname{Hom}_{U_w}(\pi_i,\chi_w)\ne 0}
           \langle y,\pi_i\rangle_w=1.
$$

## The two smaller packets

Write $y$ as the image of an additive class $x$ under `X.equiv w`.
Then $x\ne 0$, since the isomorphism sends zero to the identity.
Apply `connectedDistribution` to the presentation in `X.labels w` to
obtain a connected sign $s$ with full class $q(x)\ne 0$. Take the
split, comparison and tensor relation supplied for this sign.

By [`splitDescent`](DescentProof.md), both factors have strictly smaller
standard dimension. Temperedness passes to both, and all three Arthur
elements vanish. At each regular orbit on the product side, apply the
two induction hypotheses at the respective Whittaker data assigned by
the comparison. Then [`productStrong`](ProductProof.md) gives strong genericity for the
external tensor products with the product pairing. Each factor pairing
has identity value one by `ClassicalPacket.trace_one`, which evaluates
trace compatibility at the zero argument of the additive character.
Thus the stable weights of the product are all one, independently of
the orbit.

## Equality on matching tests

For a matching pair $f,f'$, `Comparison.realize` supplies a connected
test for $f$ and a matching sum of $n$ tensors for $f'$. Write $u_m,v_m$
for the corresponding tests on the factors. Apply [`splitTrace`](SplitTraceProof.md)
with the character restriction identities, the three vanishing Arthur
elements and the assumed `TensorRelation` at this very $n$, which may be
zero. With the factor labels at their base data and the original labels
at $w$, the resulting equality is

$$
\sum_{(j,k)}\sum_{m\in\mathrm{Fin}(n)}
  \theta^+_j(u_m)\theta^-_k(v_m)
=\sum_i \eta_i(x)\theta_i(f).
$$

The individual product character formula in `Factors.ExpandsTest`
identifies each inner sum with the character of the corresponding
external tensor product evaluated at $f'$. On the right, `X.trace`
identifies $\eta_i(x)$ with $\langle y,\pi_i\rangle_w$. These are the
two weighted distributions required by [`regularTest`](RegularTestProof.md). Its normalized
comparison proves the displayed sum over generic members, so `component`
gives a unique generic member whose pairing is identically one.

This is the nonsingleton step of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Corollary D.1.3, pp. 180–181,
using equation (†) and the character comparison of D.3, pp. 182–185
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The formal step uses the degree bounds for the individual factors in
place of the packet size comparison on p. 181. The split realizations,
normalized regular comparison and tensor character relations remain
hypotheses.
