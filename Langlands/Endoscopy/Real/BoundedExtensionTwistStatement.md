# Comparing arbitrary bounded extensions

`Langlands.Endoscopy.Real.BoundedExtensionTwistStatement` states the character comparison on a fixed Hilbert space. `BoundedExtensionTwistStatement.weightedTrace` proves a conditional application to integrated traces.

## The character comparing two extensions

Let $G$ be a group with a topology, $A$ a group acting by automorphisms on $G$, and $\pi$ a nonzero irreducible unitary Hilbert representation of $G$. Suppose $P,Q$ are representations of $G\rtimes A$ on the space of $\pi$ by bounded operators whose restrictions are both equal to $\pi$. The statement asserts that there is a unique multiplicative character $\chi:A\to\mathbb C^\times$ with

$$Q(g,a)x=\chi(a)P(g,a)x.$$

Boundedness refers to each individual operator. There is no uniform bound, continuity or unitarity assumption on the two extensions. No finiteness or commutativity is assumed for $A$.

This is a derived form of Schur's lemma. The operator $P(1,a)^{-1}Q(1,a)$ commutes with $\pi(G)$ because both extensions implement the same automorphism. It is invertible, so its scalar is nonzero. Comparing products then forces multiplicativity. Consequently, starting from one matched extension on a fixed space, simultaneous twisting can reach every bounded extension on that space when the matching respects component twists.

## The integrated comparison

Assume both the character comparison and `Langlands.RealReductive.CosetTraceTwistStatement`. Take a homomorphism $q:C\to A$ and a label $\rho$ extending a character of its kernel. The conditional theorem gives a unique comparing character $\chi$ satisfying the operator equation above and the following comparison for all tests at once.

Take any subgroup $H$ of $G$ equipped with the Borel measurable structure and a measure $\mu$. Suppose the test $f:G\to\mathbb C$ gives an ordinary integrated operator of trace class for $\pi$ on $H$ in the sense of `HasTraceOn`. For $s\in C$, put $a=q(s)^{-1}$. Then the integrated operators for $f$ with right factors $P(1,a)$ and $Q(1,a)$ have traces $c,d$ in the sense of `HasTwistedTraceOn`, and

$$\rho(s)c=(\rho\otimes(\chi\circ q))(s)d.$$

Lean first extracts the unique character. It applies the integrated twist statement using the identity equivalence and the pullback of $\chi$ by the component projection. The pullback is trivial on $G$, so the test stays fixed and $d=\chi(a)c$. Multiplicativity gives $\chi(q(s))\chi(a)=1$. This proves the equality, and uniqueness follows from the operator equation alone. The formula uses the contragredient label at $s^{-1}$, which contributes $\rho(s)$.

## Sources and scope

The arbitrary extension and its weight occur in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendix E.1, (ECR) items (5)–(6), p. 196. Source `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. For simultaneous twists in the cyclic case see Kaletha, arXiv:2210.02519v2, §7.3 after (7.3.1), source `kaletha-disconnected-2210-02519-v2`, SHA-256 `8222d475faaccf2df5f3b2e5ba29d35e575feb6558c5e5d5ca93b00719270986`. The component convention follows Kaletha and Mezo, arXiv:2605.06922v1, (6.1.1), p. 38, source `kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`. The existence of an initial matched extension, equivariance of the packet correspondence, the ordinary trace theorem for smooth tests, and endoscopic transfer remain separate inputs.
