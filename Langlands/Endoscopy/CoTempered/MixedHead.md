# The residual Langlands quotient in the mixed packet

`MixedHeadStatement` is a conditional coefficient calculation for AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, pp. 132–134. It combines the pairing formula on pp. 132–133 with the transfer calculation in Lemma 7.6.1. The extension of that calculation to component representatives other than zero is an explicit hypothesis.

Write $x,y,z$ for the tempered base, the mixed parameter and its diagonal restriction, respectively. The last two keys are on the same group. Write $I_i$ for the standard module attached to occurrence $i$ of the base packet. In the application it is induced from $\Delta([-(a-1),a]_\rho)$ and that tempered member, with $2a=n+1$ in `MixedBlocks`. `MixedHead.Family` supplies the modules, their complete composition multiplicities as formal characters on admissible irreducibles, and their distinct non-tempered heads $Q_i$. The heads have multiplicity one in their own standard modules, and all other constituents are tempered. These conditions include the multiplicity in the composition series, which does not follow just from uniqueness of the irreducible quotient.

`MixedHead.Comparison` specifies an additive map $e$ from representatives for $y$ to those for $x$, intended to kill the mixed generator and retain the base generators. The diagonal term uses a function $c$ into representatives for $z$. Its value at zero is the sum of the prescribed generators at lengths $n$ and $n+2$, omitting length zero. The two maps preserve the determinant. For a representative $s$, the hypothesis on matching tests is that
$$
\sum_i \langle e(s),i\rangle_x\Theta_{I_i}(f)
 -\sum_k\langle c(s),k\rangle_z\Theta_{\pi_k}(f)
$$
equals the component index times the sum of endoscopic values at $s+s_y$, with $s_y$ the Arthur element. This is required on the allowed tests for $s$. The matching uses finitely many tests whose evaluations on every irreducible sum to the original evaluation. For the full even orthogonal group the determinant twist actions, commutation and test restrictions in `TwistComparison` are also required.

Assume ECR2 and character independence at $y$, and a paired packet of tempered members at $z$. The conclusion at zero is precisely the integral transfer formula used in `MixedInputs`, with signs given by the diagonal pairing at $c(0)$. Each $Q_i$ occurs once in the mixed packet, and its occurrence has pairing $s\mapsto\langle e(s),i\rangle_x$ on every representative. The coefficient comparison isolates $Q_i$ because the correction and all other constituents are tempered. No multiplicity assertion for the tempered part of the mixed packet is needed.

The statement leaves the identification of the three keys, the particular maps on generators, the structure of the standard modules, and transfer of the twisted exact sequence to the application.
