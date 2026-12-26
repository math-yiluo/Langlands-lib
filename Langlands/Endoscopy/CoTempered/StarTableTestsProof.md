# Proof of the ordinary test criterion on a packet table

`starTableTests` proves `StarTableTestsStatement` of the module `Langlands.Endoscopy.CoTempered.StarTableTests`, the reduction for the ordinary transfer diagram of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix C, pp. 171–173. Given `LocalIndependenceStatement` and the data `A₀`, the proof builds one family of tests, `fullTests`, and checks both implications for it at every choice of transfers, key and vector $s$.

## The tests

The index type of `fullTests` is `Full B`: a group $H$ of the table with a test $f$ on $H$. Evaluation projects a formal character on the disjoint union `TableIrr B` to the fiber over $H$ and evaluates the resulting character at $f$. The pairing and interpolation are those of `A₀`.

**Separation.** Let $w$ be annihilated by every full test, and fix a group $H$. The first conjunct of `LocalIndependenceStatement`, applied to the local group `B.Y.group H`, gives linear independence of its distribution characters. The map sending a distribution to its function on Schwartz–Bruhat tests is linear and injective, so the actual character functions `B.S.theta H` are independent as well. By `Spectrum.realize_injective` the restriction of $w$ to the fiber over $H$ is zero. As $H$ is arbitrary, $w = 0$.

**Descent.** Let $s$ be a finite set of formal characters and $t$ a finite set of pairs of inputs. Apply the descent of `A₀` to the finite set of irreducibles $\bigcup_{w \in s} \operatorname{supp} w$ and to $t$. The identity on pairs is used unchanged. For $w \in s$ write $w = \sum_{p \in \operatorname{supp} w} w(p)\, \delta_p$. Both sides of the required identity are linear in $w$. After exchanging the two finite sums, each term is $w(p)$ times the descent identity for the irreducible $\delta_p$, with the same coefficients and the same tests.

## The two endpoints

For a key $y$, the packet sum `vec B y` is the sum of the point masses at the occurrences of `B.packet y`. Each of them lies in the fiber over the group of `B.P y`, so the sum is concentrated on that group. The negative and positive keys of the table choice satisfy `B.P key = factor.param`. The hypothesis `Endpoints` therefore places the first input $u$ on the group of the negative factor and the second input $v$ on the group of the positive factor. This makes the hypotheses `Concentrated` and `Tensors` applicable to $u$ and $v$.

**Conversion of connected evaluations.** Let $e$ be an equality `B.P y = P` with Arthur element of `B.P y` equal to $0$, and let $f$ be a connected test on the group of $P$. Then `MixedStable.ordinary B P.group f (vec B y)` equals `B.S.connectedValue P (e ▸ B.packet y) f`. After substituting $e$, `DerivativeRank.project_packet` identifies the projection of the packet sum with the packet vector at $0$, in which every weight is $1$. `Spectrum.realize_single` turns this into the sum of the character values at $f$. On the other side `connectedValue` is `Spectrum.distribution` at $s = 0$. Its weights are the pairings at the class of $0 + s_\psi = 0$, hence equal to $1$. Both sides carry the inverse of the component index of $P$.

The table choice defines the factor packets of `Transfers.E` as the packets at the two chosen keys, transported along these equalities. Apply the conversion with the positive test to $v$ and with the negative test to $u$. The product of the two normalized connected evaluations in `Tensors` is then `Endoscopic.value`, which also takes the positive factor first.

## The two implications

**`Concentrated` gives `Graded` and `Other`.** Let ⟨H, f⟩ be a full test. If $H$ is the group of `B.P x`, its evaluation is the test $f$ on that fiber. Otherwise it vanishes on every character included from the fiber over the group of `B.P x`, because the fibers over distinct groups have disjoint images in `TableIrr B`. By the first part of `Concentrated` its pairing with $u$ and $v$ also vanishes. For `Other`, each test on the complementary component of a full even orthogonal group is the one-term expansion with coefficient $1$ of the full test at that group. Its pairing with $u$ and $v$ vanishes by the second part of `Concentrated`.

**`Tensors` gives `Matched`.** Keep the coefficients, tests and matching connected pairs of the expansion supplied by `Tensors`, and take as full tests the tests $k_j$ at the group of `B.P x`. Their evaluations are the tests $k_j$ on that fiber by definition. The pairing identity of `Tensors`, rewritten with the conversion at both endpoints, is the identity required by `Matched`.
