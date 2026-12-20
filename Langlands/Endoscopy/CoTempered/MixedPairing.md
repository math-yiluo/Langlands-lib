# The Aubert pairing comparison at a singleton occurrence

`MixedPairingStatement` isolates the coefficient argument of Lemma 4.4.4 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed pp. 89–91. It is designed for the application to one mixed parameter on p. 135. The input includes compatibility of duality with endoscopic transfer and the comparisons on its two factors. The conclusion about individual pairings is restricted to a class occurring once in the first packet.

Take two keys $x,y$ with paired packets in the same table. Write $U$ for an additive isomorphism of their groups of component representatives preserving the determinant, $J$ for an equivalence of irreducible classes, and $\epsilon$ for the sign of the signed operation $[\pi]\mapsto\epsilon(\pi)[J\pi]$. The two groups have the same kind. The intended operation is Aubert duality from the packet for an A-parameter to the packet for its swap. In §7.6, $x$ is on the side of $\widehat{\psi'}$.

For a representative $s$ the ordered endoscopic factors are those of the table at $x,s$ and $y,Us$, including the admissible twists. `MixedPairing.Factor` requires a signed equivalence on the corresponding irreducibles and a comparison on connected tests. Transforming the normalized source sum with its Arthur weight gives the target connected distribution multiplied by a sign $b_+(s)$ or $b_-(s)$. Set $b(s)=b_+(s)b_-(s)$. Thus the identification of $b(0)$ with the original twisted GL sign and of $b(s)$ with the product of untwisted signs used in the literature requires the appropriate sign normalizations and twist invariance.

`MixedPairing.Comparison.commute` specifies the transfer identity on tests allowed by the support clause of ECR2. The target test has the same irreducible character values as a finite sum of allowed tests admitting matching pure tensors. The normalized signed source sum, with weights at $s+s_x$, equals the sum of the products of the two transformed connected distributions at these tensors. Here $s_x$ is the Arthur element. For a full even orthogonal target the additional `TwistComparison` supplies splitting of tests, determinant actions on packet occurrences and commutation of the signed operation with twisting. These hypotheses keep track of the component where the character identity is valid.

Assume ECR2 and linear independence of irreducible characters at $y$. The conclusion is equality of the multiplicity of every $\pi$ at $x$ and that of $J\pi$ at $y$. If this multiplicity is one, let $j,k$ be the corresponding occurrences. Then

$$
 b(0)\langle s_y,k\rangle_y=\langle s_x,j\rangle_x\epsilon(\pi),
 \qquad
 \frac{\langle Us,k\rangle_y}{\langle s,j\rangle_x}=\frac{b(0)}{b(s)}.
$$

The multiplicity assertion comes from the two choices $s=s_x$ and $Us=s_y$. Each makes one side of the coefficient comparison an unsigned count up to an overall sign. Using both choices gives both inequalities, even if pairings vary among occurrences of one class. The singleton restriction then permits individual coefficient comparison without a general packet multiplicity theorem.
