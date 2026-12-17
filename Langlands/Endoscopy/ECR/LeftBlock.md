# The left Jacquet block and dual support deletion

The ordinary restriction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.3 before Lemma C.3.1, involves a prescribed supercuspidal factor at each end of an ordered Levi. This module derives a formula for the first factor on exact Grothendieck groups.

For positive $a,b$ and a representation $\tau$ of $\mathrm{GL}_a(E)$, `leftJacquet` applies normalized Jacquet restriction in block sizes $(a,b)$ and then projects on the $\tau$ class of the first block. Assume $\tau$ is admissible and irreducible and realizes the cuspidal datum $\rho$. Write $t$ for the support-adjusted Aubert involution. With the rank transport $a+b=b+a$ implicit, `adjusted_reversal` proves

$$
 P^{\mathrm{right}}_\tau J_{b,a}(t x)=t\big(P^{\mathrm{left}}_\tau J_{a,b}(x)\big).
$$

On an external product of simples, `leftProjection_cutTensor` uses irreducibility of the product and the singleton support criterion to select exactly those first factors with support $\{\rho\}$. Adjusting both factors preserves this criterion and adjusts the surviving second factor. For a simple ambient class, `projection_reversal` exchanges the two projections for the alternating operators. On each irreducible constituent of its Jacquet module, `CutPair.adjusted` identifies the Levi operator multiplied by the ambient support sign with the product of the two adjusted operators. The constituent calculation extends by composition factors, then by linearity in the ambient class.

Under the binary product exactness and graded induction ring laws used to define support deletion, `dualDeletion_jacquet` follows from the right block formula and $t^2=1$. It identifies the graded image of `leftJacquet` with support deletion conjugated by $t$. This calculation concerns ordinary classes with positive residual rank. It gives no scalar on a twisted extension.
