# Co-tempered character sums

This is the finite distribution calculation in the proof of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Theorem 5.4.1, pp. 102–103. It gives conditional implications for the principal and two-factor character relations of §1.6.

`AubertData S P` uses the occurrence presentation of the target parameter $P=\widehat\varphi$. The input `old` represents the tempered packet with its pairing already transported to this presentation. Its labels are classes in the supplied spectrum. The weight strings have lengths given by the Arthur dimensions of the good blocks of $P$, with reversal by an involution and equal class multisets on isomorphic blocks. The output `packet` retains all occurrences, applies `dual` to the labels and multiplies their pairings by the overlap character. Write $c(x)$ for this character evaluated on the image of $x$ in the component quotient.

Two inputs encode the representation theory used in the calculation. The old pairing at $s_P$ is $\beta(\varphi)\beta(\pi)$ as in Proposition 5.1.2. The supplied virtual character at $x$ agrees on allowed tests with $\beta(\pi)\Theta_{\widehat\pi}$. The dependence on $x$ allows the choice of $D_{G^\bullet}$ in the proof of Lemma 4.4.4(2). For the even orthogonal group outside the plus subgroup one uses the other component and the full group involution. Inside the plus subgroup one uses the identity component. These inputs do not assert any character identity on a test with the wrong support.

`Parameter.sArthur_eq` computes the coordinates of the sum of the even generators. The weight string calculation `coTemperedPacket_arthurElement` then shows that the correction at this sum is one. Multiplicativity of the characters at $x+s_P$ gives `pairing_shift`. Applying the virtual character identity term by term gives `distribution`,

$$
\Theta_{P,x}(f)=c(x)\beta(\varphi) A_x(f),\qquad
A_x(f)=[G:G^\circ]^{-1}\sum_j\langle x,\pi_j\rangle_\varphi\,\Theta_{D_{G^\bullet}(\pi_j)}(f).
$$

Here $A_x$ is `aubertSum`. At zero every connected test extended by zero has the required support and $c(0)=1$, giving `connectedValue`.

* `ecr1` assumes that $A_0$ transfers to the supplied twisted GL virtual character and that multiplication by $\beta(\varphi)$ gives the extended GL character. Substituting these identities gives the principal relation.
* `ecr2` assumes that the two specified packets are outputs of this construction, that $A_x$ transfers to the product of the corresponding connected virtual sums, and that $c(x)\beta(\varphi)=\beta_+\beta_-$. Regrouping the signed product gives the two connected packet values, each with its own index normalization.

The construction does not supply the tempered packet, the weight decomposition, the Aubert character identities, the GL normalization, the sign comparison or the geometric transfer theorems. In particular these implications alone do not establish the full classification or Theorem 5.4.1 for actual groups.
