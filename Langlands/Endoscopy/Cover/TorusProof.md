# Proof of the torus cover correspondence

`torusCover` proves `TorusCoverStatement` in `Langlands.Endoscopy.Cover.Torus`. The kernel comparison uses only the torus and field hypotheses. The character and parameter correspondence also assumes ordinary torus Langlands duality (`IsOrdinaryTorusLLC`) and bounded cochain lifting (`BoundedCochainLifting`). The construction follows T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.1 Definition 2.1.1 and (2.1.1), §2.2 (2.2.1), Proposition 2.2.2, (2.2.2) and Corollary 2.2.4(3)–(4), pp. 10, 12–14.

## The kernel and its continuous characters

By `LocalDuality.torusFundamental` the cocharacter module of a torus maps bijectively and equivariantly to its algebraic fundamental group. Applying cocycle pullback and then Pontryagin duality to the inverse gives an inverse to `torusKernelMap`. Both composites are checked by evaluation on cocycles and cocharacters.

For a discrete abelian group $Z$, `evalDual` sends $z$ to the continuous character $\kappa\mapsto\kappa(z)$ of $Z^\vee$. The theorem `evalDual_bijective` identifies $Z$ with its Pontryagin bidual. To see injectivity, a nonidentity element is detected by a character into $\mathbb Q/\mathbb Z$ by `CharacterModule.exists_character_apply_ne_zero_of_ne_zero`. We embed this quotient into $\mathbb R/\mathbb Z$ and then into the circle, adapting the argument of `Langlands.HarmonicAnalysis.CharacterSeparation`. For surjectivity, the subgroup of evaluations separates points of the compact dual. The conclusion follows from `CompactCharacterCompleteness.eq_top_of_separates`. We apply this to the discrete cocycle group and compose the given finite character $x$ with the inclusion of roots of unity in the circle. The result is evaluation at a unique $t$ by `represents_unique`. Since every $\kappa$ then satisfies $\kappa(t^n)=x(\kappa)^n=1$, injectivity of evaluation gives $t^n=1$ in `represents_pow`.

## From cochains to characters

Write $P$ for `UniversalTorusCover`, $S$ for the base and $d$ for the negative differential. A bounded lift $b$ of $t$ exists by assumption. In multiplicative notation the relation $db=t$ means

$$b(wv)=b(w)\,{}^{q(w)}b(v)\,t(q(w),q(v)).$$

Here $b$ denotes both the bounded pair and its cochain when evaluated on $W$. This sign makes $w\mapsto (b(w),q(w))$ multiplicative for the positive twist in (2.2.2). The quotient $c/b$ of any twisted cochain over $t$ by that lift is an ordinary continuous cocycle. The fiber criterion for $L$ identifies equality of the corresponding ordinary characters with difference by a principal cocycle on the twisted side. Conversely, multiplication by $b$ carries any representative of an ordinary character to a twisted cochain. This proves the first equivalence, `cochainOrdinaryEquiv`.

`dualPullbackExact` gives local compactness, topological exactness and character descent for $P$. The map sending $\chi$ to $(s,\lambda)\mapsto\lambda(b)\chi(s)$ is injective by surjectivity of the projection. Its image consists of all continuous characters restricting to $x$ on the kernel, by descent. This is `ordinaryOverEquiv`. `finitePushout` identifies this fiber with the genuine characters of the finite pushout and proves the covering assertion.

For a second bounded lift $b'$, the ratio $k=b/b'$ is in $\ker d$. By the defining equation of the pullback, $\lambda(k)=L(k)(s)$, where $k$ on the right denotes its underlying ordinary cocycle. Replacing $c/b$ by $k(c/b)$ therefore preserves the formula for the character. In particular, for every choice of $b$ with $db=t$ the same character satisfies

$$\theta_c(u(s,\lambda))=\lambda(b)L(c/b)(s),$$

where $u$ is the map to the finite pushout. Finally the inverse of the resulting equivalence followed by the class comparison in `torusLGroup` gives the parameter corresponding to that character, with the specified representative. The topological group, Hausdorff and local compactness hypotheses on $S=T(F)$ follow from the affine point results for the smooth affine torus.
