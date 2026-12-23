# The real torus cover and its projective characters

`Langlands.Endoscopy.Cover.RealTorusStatement` gives the comparison of extensions and character labels in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 2.9.3 and Corollary 2.9.4, p. 43. For the E-groups see `RealEGroupStatement`. The classical real inputs come from Adams and Vogan, *L-Groups, Projective Representations, and the Langlands Classification*, Amer. J. Math. **114** (1992), §5, pp. 70–73.

Use the discrete two-element Galois group $\Gamma$ and integral action on $M$. In the torus application take the cocharacters for $M$, the real Weil projection for $q:W\to\Gamma$, and $T(\mathbb R)$ for the locally compact Hausdorff abelian group of points. Supply the topologically exact abelian extension $D$ of these points by the discrete coinvariants $M_\Gamma$ as in Adams–Vogan (5.3)(b)–(c), with Hausdorff total group $A$. The input $L$ is the ordinary torus correspondence `IsOrdinaryTorusLLC`. `BoundedCochainLifting` is the bounded lifting input of Kaletha Lemma 2.2.1.

## Projective correspondence input

`IsAdamsVoganFamily` uses the inverse direction of the correspondence of Adams–Vogan Theorem 5.11 on representatives, with E-group written in the twisted coordinates of `RealEGroup`. It takes a family $P(t,a)$ of continuous complex characters of $A$, indexed by a normalized two-cocycle $t$ and a parameter cochain $a$ over $t$. It assumes three properties.

* Restriction to $M_\Gamma$ equals the character $t(\sigma,\sigma)$ as in (5.3)(d) and Definition 5.4.
* For $t=1$ the character is the pullback of $L(a)$.
* Multiplying cochains multiplies their projective characters across types.

The last two properties specify the normalization and tensor compatibility used here. They are explicit hypotheses in addition to the fixed-type description of Theorem 5.11. The statement does not require a bijection as input, nor does it construct the analytic extension (5.3) or prove the classical correspondence. It applies to any such data.

## Conclusions

There is a unique continuous homomorphism $z:A\to T(\mathbb R)_\infty$ with the stated comparison and evaluation properties. It lies over the identity, induces `realEmbedding` on kernels, and is injective. For a bounded pair $b=(t,a)$ the evaluation of the dual coordinate of $z(x)$ at $b$ is the unit-circle part of $P(t,a)(x)$. `RealComparison` identifies the extension at infinity with the pushout of $D$ by the kernel inclusion. For every finite-order character $\chi$ it identifies the finite extension with the pushout of $D$ by the restricted character, compatibly with $z$.

`RealTorusMatching` gives equivalences from cochain classes to genuine characters and from genuine characters to parameter classes, with the graph specified by the cochain coordinate. For $t$ representing $\chi$, the genuine character associated to $a$ pulls back along $A\xrightarrow{z}T(\mathbb R)_\infty\to T(\mathbb R)_{\chi,n}$ to $P(t,a)$ itself, including for unbounded parameters.
