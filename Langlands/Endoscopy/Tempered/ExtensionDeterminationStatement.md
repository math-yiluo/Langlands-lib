# Determination of the paired inducing operator

`Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement` isolates the uniqueness argument behind the normalization by a twisted character identity. The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.7 p. 24, §1.10 p. 30, Lemma 6.3.1 and its proof pp. 106–107, and §D.2 pp. 181–182. The lemma checks alternative operators against the defining identity. The proposition here states a sufficient criterion for that check to determine each operator. It is a deduction in smooth representation theory.

Let $M$ be a locally compact, totally disconnected Hausdorff group with Borel measurable structure and Haar measure $\mu$. Let $\theta$ be a continuous group automorphism of finite order and $(\pi_a)_{a\in J}$ a finite family of pairwise inequivalent irreducible admissible complex representations. The type `Extension θ π` is the type of linear equivalences $A$ satisfying $A\pi(m)=\pi(\theta(m))A$. Equivalently $A$ intertwines $\pi\circ\theta^{-1}$ with $\pi$. This last convention gives the arrow in the diagram on p. 30 for conjugation by the chosen representative. The type records the **product** of a component pairing and the extension operator at one element. It imposes no power law on that product.

For such families $A$ and weights $c:J\to\mathbb C$, `extensionCharacter` is the distribution

$$F_A(f)=\sum_{a\in J}c_a\operatorname{tr}(\pi_a(f) A_a).$$

`BaseChange.twistedDistribution` uses this order. The integrated operator has finite rank, so cyclicity gives the order on p. 30 as well. Each index represents a fixed inducing class. When repeated occurrences use the same operator on the chosen model, $c_a$ is the sum of their weights, including any common index factor. In particular, repetitions of weight one give the positive integer multiplicity.

The statement asks that $F_A(f)=F_B(f)$ for each $f$ in a set spanning the Schwartz–Bruhat space of $M$. It concludes $A_a=B_a$ for every $a$ with $c_a\ne0$. For example, one can establish the equality on each such test by comparing both sides with the same endoscopic value. The intended argument extends to all tests by linearity, writes $B_a=z_a A_a$ by Schur's lemma and uses `BaseChange.twistedDistribution_linearIndependent_of_iterate` to get $c_a(z_a-1)=0$.

This module states the proposition. It gives no existence of matching tests or extensions. It requires a spanning set on the group used for detection. Tests supported only on the identity component of a disconnected group need a separate restriction argument. Distinct extension operators attached to repeated occurrences of a single class cannot in general be recovered separately by the weighted sum.
