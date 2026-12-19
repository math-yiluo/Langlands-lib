# Descent of fixed hyperspecial cosets from the completed unramified extension

This module states, and does not prove, `IntegralFixedCosetDescentStatement`
(namespace `Langlands.Endoscopy.Weighted`): the implication

`IntegralFixedCosetCompletedStatement → IntegralFixedCosetStatement`.

So the fixed-coset assertion over a local field $F$ (module
`IntegralFixedCoset`) follows from the same assertion over the completion $L$
of the maximal unramified extension of $F$ (module
`IntegralFixedCosetCompleted`), for all data satisfying the common
hypotheses.

## Mathematical content

The implication is stated in one universe `u`, and the premise is used for the
same data $F, G, M, \alpha, m, D, i, N, e$ as the conclusion. The following
argument explains why it holds; this module does not formalize it.

Let $x \in G(F)$ with $x^{-1}\alpha(x) \in K = M(\mathcal O_F)$, and view
$x$ as a point of $G(L)$, where $L$ is `CompletedField F`. Its image
$x^{-1}\alpha_L(x)$ lies in $M(\mathcal O_L)$, so the statement over $L$ gives
$x = j_L(d)\,k$ with $d \in D(L)$ and $k \in M(\mathcal O_L)$. Let $\tau$ be
the automorphism of $L$ induced by a Frobenius element. Since $x$ is
$\tau$-fixed, the cocycle $a = d^{-1}\tau(d)$ satisfies
$j_L(a) = k\,\tau(k)^{-1}$. As `e.hom` is a closed subgroup, a point of $D(L)$
whose image lies in $M(\mathcal O_L)$ is an integral point of the model $N$,
so $a \in N(\mathcal O_L)$. Lang's theorem over $\mathcal O_L$ for the
reductive model $N$ gives $b \in N(\mathcal O_L)$ with $b\,\tau(b)^{-1} = a$,
that is $a\,\tau(b) = b$. Then $d b$ is $\tau$-fixed, hence a point of $D(F)$,
and $j_L(db)^{-1} x = b^{-1}k$ is $\tau$-fixed and lies in $M(\mathcal O_L)$,
hence lies in $K$.

## Source

J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales*, manuscript dated 15 May 2006, source
`waldspurger-endoscopie-tordue-2006-manuscript`, end of the proof of
Lemma 5.7(i) (p. 66): from $x \in G_\eta(F^{nr}) K(\mathfrak o^{nr})$ the
manuscript concludes $x \in G_\eta(F) K(\mathfrak o)$ by Lemma 4.2(i)
(p. 46), applied to the hyperspecial subgroup
$K_\eta(\mathfrak o) = G_\eta(F) \cap K(\mathfrak o)$ of $G_\eta(F)$
(Lemma 5.5, pp. 63–64). Lemma 4.2(i) states that for a hyperspecial group
scheme $\mathcal K$ and a Frobenius element $\varphi$, every
$x \in \mathcal K(\mathcal O^{nr})$ is $y\,\varphi(y)^{-1}$ for some
$y \in \mathcal K(\mathcal O^{nr})$, where $\mathcal O^{nr}$ is the
completion of $\mathfrak o^{nr}$, that is $\mathcal O_L$; it is the Lang step
of the argument above, with the model $N$ in the role of $K_\eta$. The
statement itself is a derived formulation: the manuscript does not single out
this step as a separate lemma.
