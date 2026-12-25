# Proof of the twisted torus and Weyl stabilizer assertions

`Langlands.Endoscopy.TwistedTransferFactor.stabilizer` proves [StabilizerStatement](Stabilizer.md). Its first component is the theorem `toral_stabilizer`, which needs only a field of characteristic zero with the given split pinning; algebraic closedness is not used there. The second component is the Weyl stabilizer argument of Kottwitz–Shelstad Lemma 3.3.C(2) for a norm chart satisfying `WeylCompatibility`.

Throughout, $T$ is the torus of the pinning $P$, included in $G$ by the pinning, $a$ is the automorphism of $T$ induced by the pinned isomorphism (whose underlying automorphism of $G$ is $\operatorname{Int}(e)\theta$), and
\[
 C=\{x\in G(K)\mid x^{-1}te\,\theta(x)=te\}
\]
is the twisted stabilizer of $te$, the subgroup `(rationalTwist θ).centralizer (rationalPoints.map P.inclusion t * e)`. The proof works with all of $C$, an abstract group of $K$-points, and never passes to an identity component, so every component of the twisted centralizer is covered.

## A regular cocharacter fixed by the pinning

Let $\nu$ be the sum of the positive coroots (`BasedBorelExponent.positiveCorootSum`). The permutation of the roots induced by the pinned isomorphism preserves the heights of coroots, since it permutes the simple coroots and respects integral linear combinations (`coroot_height`). Thus it preserves $\nu$. The pairing of any root with $\nu$ is twice its height by [the positive coroot sum formula](../../GroupScheme/Reductive/BasedAffineBorel.md), and heights of roots are nonzero, so $\nu$ is regular (`fixed_regular`).

Let $x\in G(K)$ commute with every point of $T(K)^a$ (`mem_torus_of_commutes`). Each value $\nu(z)$, $z\in K^\times$, lies in $T(K)^a$, so $x$ commutes with it. Since $K$ has characteristic zero it is infinite, and [detection on rational points](../../GroupScheme/Rational/SplitTorusRationalDetection.md) (`IsSplitTorus.hom_ext_kpoints` for the split torus $\mathbb G_m$) shows that the morphism $\nu\colon\mathbb G_m\to G$ equals its conjugate by $x$. Hence $x$ is a point of the centralizer of $\nu$ (`centralizerPoints_le_torusCentralizer`, `torusCentralizer_gm_eq_dynamicCentralizer`). The [centralizer of a regular cocharacter](../../GroupScheme/Absolute/RegularCocharacterBorel.md) of a split maximal torus of a connected reductive group is that torus (`centralizer_comp_eq_range_of_isRegular`), giving $x\in T(K)$.

## The full twisted stabilizer

For $s\in T(K)$ the twisted conjugation formula is (`toral_action`)
\[
 s^{-1}\,te\,\theta(s)=s^{-1}t\,a(s)\,e,
\]
because $e\theta(s)e^{-1}=a(s)$. As the pinning is injective on points, $s\in C$ exactly when $a(s)=s$ (`toral_mem`): the intersection $C\cap T(K)$ is $T(K)^a$, a subgroup that may be disconnected.

If $C$ is commutative, every element $x\in C$ commutes with $T(K)^a\subseteq C$, hence lies in $T(K)$ by the preceding section, and then in $T(K)^a$ by the formula. So $C=T(K)^a$. Conversely, if $C=T(K)^a$ then $C$ is commutative because $T(K)$ is. This is the first assertion (`toral_stabilizer`).

## The target Weyl stabilizer

Now let $N$ be a [norm chart](../SimultaneousTransfer/GeometricNorm.md) with source pinning $P$, target pinning $Q$ with torus $T_H$, origins $e,e'$ and quotient map $\xi\colon T\to T_H$, and assume `WeylCompatibility`. Let $t\in T(K)$ have commutative twisted stabilizer $C$, and let $y\in H(K)$ normalize $T_H(K)$ and commute with $\xi(t)$.

`WeylCompatibility` provides $x\in G(K)$ fixing $e$ under twisted conjugation such that for every $w\in T(K)$ there is $w'\in T(K)$ with $x^{-1}wx=w'$ and $y^{-1}\xi(w)y=\xi(w')$. Let $u$ be the element attached to $w=t$. Since $y$ commutes with $\xi(t)$ and the target pinning is injective on points, $\xi(u)=\xi(t)$. By the kernel condition of the chart, $ut^{-1}=s\,a(s)^{-1}$ for some $s\in T(K)$. Twisted conjugation by $x$ sends $te$ to $ue$, and twisted conjugation by $s$ sends $ue$ back to $te$. Hence $xs\in C$ (`in_torus_of_lift`), so $xs\in T(K)$ by the first assertion and $x\in T(K)$.

Conjugation by $x\in T(K)$ is trivial on $T(K)$, so the element attached to each $w$ is $w$ itself, and $y^{-1}\xi(w)y=\xi(w)$ for all $w\in T(K)$. Since $\xi$ is surjective on points, $y$ commutes with all of $T_H(K)$. Applying `mem_torus_of_commutes` to the target pinning $Q$ with its identity automorphism, whose fixed points are all of $T_H(K)$, gives $y\in T_H(K)$.
