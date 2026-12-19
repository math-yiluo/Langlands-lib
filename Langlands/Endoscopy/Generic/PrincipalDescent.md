# Projecting principal matches and composing Lie algebra transfers

`PrincipalDescentStatement` gives sufficient geometric conditions for the two test identities in `PrincipalRegularStatement`. It separates the descent constant and positive measure factor in Varma, *On descent and the generic packet conjecture*, Propositions 6.8, 6.11 and 6.13(c), Remark 6.10 and (6.1), pp. 146–149. The intended constants are $c=c_{\mathrm{trans}}$ and $d=D(\theta)^{-1/2}D_T(\theta)^{1/2}$. The formulation in terms of lifts of tests is a sufficient criterion derived from that comparison. Existence of these lifts is an explicit hypothesis.

For a packet table entry, identify $G$ with the general linear group and $H$ with the identity subgroup of the packet group. Let $R$ be the resulting principal tests. For a linear idempotent $\pi$ on the tests of $H$, `projectedPrincipal` keeps the original matching relation only on connected tests coming from a $\pi$-fixed test. `projected` keeps the two test maps. The conclusion includes ECR1 for this restriction, assuming the original ECR1, and the exact equivalence
$$
R_{\pi}(f,h)\quad\Longleftrightarrow\quad R(f,h)\ \land\ \pi h=h.
$$
This applies even to matching pairs outside the charts. One may use the identity or the projection onto tests invariant under the outer action, as appropriate for the connected restriction of the packet characters. See AGIKMS §1.6, pp. 21–23, especially Remark 1.6.2, and Appendix D.1, pp. 180–181.

Let $A,B$ be charts for $G,H$ with test spaces on $X,Y$ respectively. The chart `B.projected π` applies $\pi$ after passage to $H$ and keeps the regular forms. Assume successive transfers $x\mapsto z\mapsto y$ through an intermediate space $Z$ exist for every input, with the following properties.

* The first relation carries $\gamma F x$ to $F'z$ whenever it carries $x$ to $z$. On related pairs $\sum_b N'_b(z)=\sum_r\Delta_r N_r(x)$, where $A_r=N_r\circ F$ are the regular forms of $A$.
* The second gives $\sum_j B_j(y)=\sum_b N'_b(F'z)$. The numbers $c,\gamma,\Delta_r$ have modulus one and $d>0$.
* For all sufficiently large scales $n$, the twisted orbital sums for $A_n(x)$ equal the intermediate forms $U_{n,i}(z)$, and these equal the stable forms $SO_i$ at $\pi B_n(cd\,y)$. Assume that matching for the supplied twisted transfer datum and $SO$ implies the table matching relation.
* A group acts transitively on the regular indices of $B$. Pullback on $Y$ permutes the regular forms accordingly and eventually intertwines the charts with pullback on $H$. Each $SO_i\circ\pi$ is invariant under this last pullback.

Then the projected chart has `AdjointTests` for $R_\pi$, and $A$ transfers to it for $R_\pi$ with constants $d,c\gamma,\Delta$. These hypotheses leave the construction of the transfer datum, the orbital and Fourier identities and the equivariance to the geometric application.
