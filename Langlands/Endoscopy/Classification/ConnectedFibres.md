# Determinant fibres and the connected character sum

[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Remark 1.6.2 (1)–(3), pp. 22–23](https://arxiv.org/abs/2410.13504v3) compare full even orthogonal packets with packets on outer orbits for the special orthogonal group. They use the inverse image under restriction to the orbit of a constituent, restrict the component character and divide the full sum by two. The formulas involve the Arthur element even at the principal argument. This module gives the corresponding finite occurrence construction and trace calculation. The representation-theoretic interpretation of the fibres on a particular test is the hypothesis `RestrictsAt`.

`OrbitFibres R d q` uses the full packet `R`, determinant twist `d` and a presentation `q` of the connected component group. Each index has a representative occurrence. Its fibre contains exactly one occurrence of each distinct full label in the representative's determinant orbit. Repeated copies of an orbit can have distinct indices. In particular there is no injectivity condition on the packet as a whole. The connected character in `labels` is the representative's pairing pulled back by `q` and is independent of the occurrence within the fibre.

`ofAction` chooses a linear order on the full labels. It retains every occurrence whose label is at most its twist and sends each remaining occurrence to its image under the given packet permutation. An exchanged pair of labels contributes one retained occurrence per copy of its smaller label. The inverse permutation supplies its partner. For a fixed label every occurrence is retained separately. This works even when the lift of the twist permutes repeated copies and its square acts nontrivially. A sign representing a connected element has determinant zero in additive notation, so the pairing is unchanged on each fibre. Neither the choice of order nor the matching of repeated copies is asserted to be canonical.

`card` gives fibre size one for a fixed full label and two for an exchanged pair. On tests supported on the identity component the two twists have equal character. Under the restriction identity, `traceWeight` gives

$$
|\mathrm{res}^{-1}(i)|\,\Theta_{\pi_j}(f)=2\theta_i(f),\qquad \mathrm{res}(j)=i.
$$

Thus each orbit occurrence contributes half of a full trace in the fixed case and one full trace in the exchanged case. This leaves open whether different orbits have equal trace on a particular test.

`arthurLift` uses the determinant of the Arthur element and injectivity of the presentation to obtain its unique connected class $z$. For any `ConnectedLabels` satisfying `Reads`, `shiftedTrace` groups the normalized distribution by fibres. For $q(x)=[s]$ it equals $\sum_i\eta_i(x+z)\theta_i(f)$. The proof cancels the component index against the factor in `RestrictsAt`. The argument uses no temperedness hypothesis.
