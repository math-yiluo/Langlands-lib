# Descent of the two operators modulo the split centre

`SplitCentreStatement` uses a number field $F$ in `Type`, as required by the restriction of scalars to $\mathbb Q$ in `RestrictionSplitCentre.CanonicalQuotient`. Let $G$ be affine connected reductive and locally of finite type. Use a monomorphically embedded maximal split torus, a generic cocharacter, relative reflection data, an Iwasawa compact for the minimal parabolic and a bijective restriction of real character parameters there. Let $A=G(\mathbb A_F)$, $\Gamma$ be the rational image and $Z=A_G$ the canonical positive split centre.

`IsSection` realizes a section with character $\chi:Z\to S^1$ as a rationally invariant function $f$ with $f(zx)=\chi(z)f(x)$, using `RationalPullback.TransformsBy`. `Descends` means there is a unique scalar function on $Z\Gamma\backslash A$ inducing the given function on $A$.

For any $F$-automorphism of $G$ with adelic map $b=\theta^{-1}$, `CentreAction` asserts the following.

* $b$ preserves $Z$ in both directions. Trivial-character sections are exactly the functions satisfying `Descends`.
* Arthur truncation preserves the character of every section, for every parameter $p$.
* Let $\omega:A\to S^1$ be continuous and trivial on $\Gamma$. For a continuous $\chi$ there is a unique continuous character $\chi'$ satisfying `CarriesCharacter`, namely $\chi'(z)=\omega(bz)\chi(bz)$. For any character satisfying this formula and any $a\in A$, the weighted pullback $U f(x)=\omega(b(xa)) f(b(xa))$ carries sections of character $\chi$ to sections of character $\chi'$, as do $\Lambda^p U$ and $U\Lambda^p$.

Thus $\chi(\theta z)=\omega(z)\chi(z)$ keeps the same character. For $\chi=1$ and $\omega|_Z=1$ both composites act on scalar functions on the canonical quotient. The result concerns transformation laws of the pointwise definitions, using Lean's total integral and sum. It makes no convergence claim for arbitrary sections.

The twisted character law is obtained by substituting $zx$ in the action of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, p. 1204. For the truncation formula in Arthur, *An introduction to the trace formula*, §13, p. 68, (13.1), the extension to the full adelic group uses that central translation changes the minimal height by a vector annihilated by the roots. This leaves all hatted cutoffs unchanged. Centrality moves $z$ through the radical and coset representatives so that every constant term acquires exactly $\chi(z)$. The scalar descent criterion follows by factoring through the equivalence relation for $Z\Gamma$.
