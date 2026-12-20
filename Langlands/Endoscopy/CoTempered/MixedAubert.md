# Transport of the induction conditions under Aubert duality

The paragraph preceding AGIKMS Lemma 7.6.1 applies the lemma on the side where the GL parameter is tempered, then invokes Aubert duality to check the conditions of Lemma 1.10.2 on the other side. `MixedAubertStatement` gives the implication for two specified presentations, conditional on the signed character identity and the inputs to the mixed induction calculation. See Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 31–32 and 133–135.

Let $p,q$ be presentations in one packet table with marked induction data $N,H$, respectively. The intended $p$ is for $\psi'$ and $q$ for $\widehat{\psi'}$. In `MixedAubert.classes` we forget admissibility proofs while retaining the full list of occurrences and all pairings. `MixedAubert.counts` does this for the residual and ambient packets and keeps the same marked summands at admissible classes. Each summand carries the proof that its inducing class is admissible, so the index type is empty at every other class.

Assume `MixedInputs` for the resulting data of $q$ and an instance of `MixedAubert.Comparison`. The latter gives embeddings $J_0,J$ of the respective irreducible classes from the $p$ side to the $q$ side. The residual embedding takes the support of the residual packet into its counterpart. For each residual class $a$ in the support the comparison requires

$$
 \sum_b \epsilon(N(a,b))\,\Theta_{J(N(a,b))}
 = \delta(a) \sum_c \Theta_{H(J_0(a),c)}
$$

on all tests of the target group, with $\epsilon^2=\delta^2=1$. Here $N(a,b)$ and $H(J_0(a),c)$ denote labels of marked summands. This is the character form of signed commutation with induction. The scalar $\delta(a)$ allows for both inducing factors and the normalization of duality. Establishing this formula for actual operators, the residual support inclusion, and the hypotheses of `MixedInputs` are separate requirements.

Under linear independence of the target irreducible characters, the statement asserts multiplicity one within each individual induction and disjointness across distinct inducing classes, for both presentations. It also asserts equality of the two multisets of labels after applying $J$ to the first. The unsigned conclusion is natural because the coefficient of a fixed character on either side is a single sign times a nonnegative multiplicity. These conditions concern individual inductions even when a class occurs more than once in the residual packet.
