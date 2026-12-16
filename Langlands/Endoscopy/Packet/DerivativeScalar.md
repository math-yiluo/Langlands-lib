# Detecting a nonzero derivative scalar

The proof of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Lemma C.3.1 and Corollary C.4.2](https://arxiv.org/abs/2410.13504v3) uses multiplicity-freeness and the comparison of weighted character sums. `StableDerivative` isolates the formal representation calculation. It assumes that each derivative has natural multiplicities, their total has only coefficients zero or one, and that total equals $\epsilon$ times the unweighted target packet. This formulation works over $\mathbb C$.

`packetVector_label` evaluates the weighted packet vector on a target label. Multiplicity-freeness leaves exactly the corresponding pairing. For a nonempty target packet this gives a nonzero vector at every component class. At zero the pairing is one, so evaluating the stable identity gives $\epsilon\in\{0,1\}$. If the order is one, the additional sign conclusion of the twisted calculation suffices to give $\epsilon=1$.

For higher orders, suppose $\epsilon=0$. At each irreducible the sum of the natural derivative multiplicities is then zero, hence each multiplicity vanishes. Every weighted derivative sum must vanish too. `one_of_comparison` rules this out using a single weighted equality with nonzero factor against a multiplicity-free nonempty target. Neither the representation-theoretic multiplicity bounds nor transfer identities are proved here.
