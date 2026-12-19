# Fixed hyperspecial cosets from the integral neutral fixed group

This module states, and does not prove, `IntegralFixedCosetStatement`
(namespace `Langlands.Endoscopy.Weighted`). It is the second conclusion of
`IntegralFixedStatement` (module `IntegralFixed`), with the first conclusion
available as a hypothesis.

## Statement

The hypotheses on `F`, `G`, `M`, `α`, `m`, `D` and `i` are those of
`IntegralFixedStatement`. Let $F$ be a characteristic-zero nonarchimedean
local field with residue characteristic $p$, $G$ a connected reductive group
over $F$ satisfying `WaldspurgerGroupBound F G`, $M$ a reductive model of $G$
over $\mathcal O_F$ and $K = M(\mathcal O_F)$ (`M.integralPoints`). Let
$\alpha$ be an automorphism of $G$ with $\alpha^m = 1$ for some $m > 0$ prime
to $p$, which extends to an automorphism of $M$ (some model homomorphism
`f : M.Hom M α.asIso.hom` with `IsIso f.hom`). Let $i : D \to G$ be a neutral
representative of the fixed subgroup (`IsConnectedFixed α i`, module
`PrimeToFixed`), and $j$ the induced map on rational points.

Suppose in addition that $N$ is a model of $D$ over $\mathcal O_F$ and
`e : N.Hom M i` a model homomorphism over $i$ such that

- $N$ is reductive (`IsReductive N.group`);
- `e.hom` is a closed subgroup (`IsClosedSubgroup e.hom`);
- $N(\mathcal O_F) = j^{-1}(K)$ (`N.integralPoints = M.integralPoints.comap j`).

Then every $x \in G(F)$ with $x^{-1}\alpha(x) \in K$ can be written
$x = j(d)\,k$ with $d \in D(F)$ and $k \in K$.

These three properties of $N$ and $e$ are the first conclusion of
`IntegralFixedStatement`, and the conclusion here is its second conclusion.
So `IntegralFixedStatement` follows from this statement together with the
existence of such $N$ and $e$, and conversely `IntegralFixedStatement` implies
this statement.

## Source

J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales*, manuscript dated 15 May 2006, source
`waldspurger-endoscopie-tordue-2006-manuscript`, Lemma 5.7(i) (pp. 65–66),
read with the conventions of the module `IntegralFixed`. In the manuscript,
$\eta$ is an element of $\tilde G(F)_{p'} \cap \tilde K(\mathfrak o)$, of finite
order prime to $p$ and in the twisted hyperspecial set
$\tilde K(\mathfrak o)$, and $\alpha$ is conjugation by $\eta$, so that
$x^{-1}\eta x \in \tilde K(\mathfrak o)$ is $x^{-1}\alpha(x) \in K$.
Lemma 5.7(i) states that the set of such $x \in G(F)$ is
$G_\eta(F) K(\mathfrak o)$, with $G_\eta$ the neutral component of the fixed
group.

Its proof first shows that such $x$ lie in $G_\eta K(\mathfrak o^{nr})$, using
the normal form $\mathrm{Int}(k)(\eta) = \nu\theta^*$ with
$k \in K(\mathfrak o^{nr})$ from the proof of Lemma 5.5 and the conjugacy of
maximal tori, and deduces $x \in G_\eta(F^{nr}) K(\mathfrak o^{nr})$ for
$x \in G(F)$. It then descends to $F$, applying Lemma 4.2(i) of the manuscript
to the subgroup $K_\eta(\mathfrak o) = G_\eta(F) \cap K(\mathfrak o)$, which is
hyperspecial in $G_\eta(F)$ by Lemma 5.5 (pp. 63–64). In the statement here,
the model $N$ with $N(\mathcal O_F) = j^{-1}(K)$ plays the role of that
hyperspecial subgroup.

The automorphism formulation follows the module `IntegralFixed`. The
inclusion $D(F) K \subseteq \{x : x^{-1}\alpha(x) \in K\}$ is elementary and
is not part of the statement.
