# Extension and multiplicity one at index two

`Langlands.RealReductive.indexTwoExtension` proves
[`IndexTwoExtensionStatement`](IndexTwoExtensionStatement.md). This is the
Hilbert space argument connecting containment on restriction with extension
in the setting of Appendix E.1 described on the statement page. The proof
uses stability as a hypothesis and requires no admissibility assumption.

## Normalizing the symmetry

Write $A=\{1,a\}$ and $\theta=\varphi(a)$. Cancellation excludes $a^2=a$,
so $a^2=1$ and $\theta^2=1$. The given unitary equivalence $U$ satisfies
$U\pi(g)=\pi(\theta g)U$. Thus $U^2$ commutes with $\pi$. The bounded
operator form of Schur's lemma,
`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute`, gives
$U^2=cI$. Evaluation on a nonzero vector shows $|c|=1$. Choose a complex
square root $z$ of $c^{-1}$. Then $|z|=1$, so $T=zU$ preserves norms and
hence inner products. It implements the same automorphism and $T^2=I$.

## The extension

Set $S(1)=I$ and $S(a)=T$. The two cases for $b\in A$ give both
$S(b)S(d)=S(bd)$ and $S(b)\pi(g)=\pi(\varphi(b)g)S(b)$. These identities
are precisely what makes $\sigma(g,b)=\pi(g)S(b)$ multiplicative for the
semidirect product law. Discreteness of $A$ gives joint continuity of
$(b,x)\mapsto S(b)x$ from continuity on each slice. Composing with the
coordinate projections and the joint action of $\pi$ gives joint continuity
of $\sigma$. Each factor preserves inner products. Restriction to $G$ gives
$\pi$ on the original Hilbert space, so every closed invariant subspace for
$\sigma$ is already trivial or the whole space.

## Surjectivity of the prescribed copy

Let $j$ be the specified isometric embedding into an irreducible unitary
$\rho$ of the semidirect product. Write $P(g)=\rho(g,1)$, $R=\rho(1,a)$
and $J=j^*$. The adjoint is nonzero since
$\langle x,Jjx\rangle=\langle jx,jx\rangle=\|x\|^2$. To prove
$JP(g)=\pi(g)J$, pair both sides applied to $y$ with $\pi(g)x$. The
adjoint identity, $j\pi(g)=P(g)j$ and unitarity reduce both pairings to
$\langle jx,y\rangle$. The vectors $\pi(g)x$ exhaust the space.

Consider the map $C=J+TJR$ back to the space of $\pi$. Since
$RP(g)=P(\theta g)R$ and $\theta^2=1$, both summands intertwine the
$G$-actions. Also $CR=TC$ because $R^2=T^2=I$. If $C\ne0$, take $D=C$.
If $C=0$, evaluating at $Ry$ gives $JRy=-TJy$, so take $D=J$. Either way
$D$ is a nonzero bounded $G$-intertwiner whose kernel is stable under $R$.

Every group element factors as $(g,1)(1,b)$ with $b=1$ or $a$, so the
closed kernel of $D$ is invariant under the whole group. Irreducibility of
$\rho$ forces it to be zero. Schur's lemma on the small space now gives
$Dj=\lambda I$. Both factors are injective and the space is nonzero, so
$\lambda\ne0$. For every $y$, the vectors $j(\lambda^{-1}Dy)$ and $y$
have the same image under $D$. Injectivity identifies them, proving that
the original $j$ is onto even when the two Hilbert spaces lie in different
universes.
