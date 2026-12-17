# The tame quotient of generic fixed Weil points

Let $R=K[[t]]$, $F=K((t))$ and let $C$ be a finite $R$-algebra with an action of a finite group $W$. Write $B$ for its normalization in $F\otimes_R C$. Assume that $F\otimes_R B\to F\otimes_R C$ is injective. A point $x$ of the generic cover in a finite Galois extension $L/F$ has distinct translates indexed by $W$, and their number equals the generic dimension of $C$. The group $I$ surjects onto $\operatorname{Gal}(L/F)$ by $\theta$ and satisfies $\theta(i)x=x\circ\pi(i)$ for $\pi:I\to W$. The character lattice $X$ has the resulting $I$-action $\alpha$ and $Y$ is its equivariant integral dual with action $\beta$.

Suppose $L$ admits tame coordinates and a compatible rotation by a primitive root of unity lifted to $I$. Let $r:B\to D$ be the integral restriction of $x$, with $D$ the integral closure of $R$ in $L$. Let $s:D\to K$ be a residue map over $R$, with $s\circ r$ fixed by $\pi(I)$.

`TameWeilQuotientStatement` gives a unique surjective homomorphism from the generic points of the fixed Weil group to $Y_I$ with the following properties.

* For every choice of tame coordinates, primitive root and compatible lift of the generator, the class of $y\in Y$ is the image of a point precisely when the branch character satisfies `tameRepresents` for $y$. This tests both valuation and the leading coefficient on the kernel of the cyclic sum.
* A point maps to zero precisely when its pullback to the normalized generic group is the generic restriction of an integral section whose reduction evaluates into the identity component of $\operatorname{Spec} K[X_I]$. The evaluation is `neronEvaluation` at $s\circ r$. The map `inertiaFixedPoint` regards invariance under $\pi(I)$ as invariance under $I$.

This comparison derives the component formula on points from tame descent and specialization. The test uses the connected component in the spectrum of the full group algebra, retaining torsion in the character quotient. It applies before identifying the fixed Weil groups with particular models of a regular centralizer.
