# The period character of the Cartan ρ-cover

`realRho` proves [RealRhoStatement](RealRho.md). The finite character and pushout results used below specialize the comparison in Kaletha, *Covers of reductive groups and functoriality*, §2.9, pp. 42–43, Corollary 2.9.2 and the pushout comparison of Proposition 2.9.3 and Corollary 2.9.4. The period convention is Adams–Vogan, *L-groups, projective representations, and the Langlands classification*, (5.1)–(5.3), pp. 69–70, with the algebraic action as in Kaletha (2.9.1).

## Descent of the half-sum

Assume the two central extensions, their comparison map and `CartanLogarithms` as in the statement. Write $v:Y\to A$ for the open quotient and $p(m)$ for the period attached to $m$. In the torus model, the topological action on $2\pi i M$ includes the sign from conjugating $i$. Thus the Adams–Vogan operator $1+\theta$ becomes $1-\sigma$ on the algebraic lattice. In that model $p(\sigma m)p(m)^{-1}$ uses the opposite sign and gives the same relations. In the abstract setting we use only the kernel condition on $v$ supplied by `CartanLogarithms` for this step.

On the logarithmic lift $Y$ form the continuous character

$$f(y)=\prod_{\alpha\in P}\exp(\ell_\alpha(y)/2).$$

Each factor squares to the corresponding root character on the Cartan. On a period this square is one. Hence inverting any such factor leaves it fixed. After reindexing the product by the given permutation of $P$ up to sign, `period_product` gives $f(p(\sigma m))=f(p(m))$. Thus $f$ kills the kernel of $v:Y\to A$. The quotient property of $v$ gives a continuous character $b$ on $A$, whose square is the pullback of $\xi_{2\rho}$ by surjectivity. This is `descend_half_sum`.

## Comparison and topology

Restrict $b$ to the discrete kernel of $D$. The square formula gives a sign character there. By [`realKernel`](RealKernelProof.md) there is a unique continuous sign character $\chi$ on the compact kernel with that restriction. Its values on periods already determine it since $M\to M_\Gamma$ is onto.

By [`realPushout`](RealPushoutProof.md) the pushout of $S$ along $\chi$ is also the pushout of $D$ along this restriction. In `square_on_pushout`, the map $(u,a)\mapsto u b(a)$ respects the central relation. It descends continuously and gives a genuine character $\theta$ on the finite cover, still squaring to $\xi_{2\rho}$ on the base.

Write $q$ for the projection from that cover. The map $x\mapsto(q(x),\theta(x))$ into `rhoCover` is injective by its restriction to the kernel. Given $(h,z)$ in `rhoCover`, lift $h$ to $x$. The ratio $z/\theta(x)$ is a sign and corrects the lift. For continuity of the inverse, `finitePushout` gives the topological short exact sequence. The finite kernel makes $q$ proper by `compactKernel_proper`. Since `rhoCover` is Hausdorff and projection to the Cartan is continuous, the displayed map is itself proper. Thus the continuous bijection is closed, which proves `square_coordinates`. The two coordinate identities give the specified projection, signs and formula on all logarithmic lifts.

## Sources

T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.

J. Adams and D. A. Vogan, Jr., *L-Groups, Projective Representations, and the Langlands Classification*, §5, pp. 69–70, `adams-vogan-1992-2374739`, SHA-256 `966f87aeec1901f5bd69c247c6b405a1a923cb18c8f91f465091a9a9a4e1aae5`.
