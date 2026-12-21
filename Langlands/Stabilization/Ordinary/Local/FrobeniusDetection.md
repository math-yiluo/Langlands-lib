# Inflation and detection for permutation tori

`Langlands.Stabilization.Ordinary.Local.FrobeniusDetectionStatement`
isolates two cohomological steps in Arthur, *A stable trace formula
III*, §8. It uses the left cocycles of
`Langlands.Endoscopy.TwistedConjugacy` with convention
$z(gh)=z(g)\,{}^gz(h)$. A coboundary has the form $a^{-1}\,{}^ga$.

## The kernel of restriction

In Lemma 8.1, pp. 120–121, (8.5)–(8.6), the action on the dual torus
factors through $\operatorname{Gal}(E/F)$, and the restriction to
$W_E$ is tested at places over the completely split places.
The following is the implication of density needed for inflation.

Let $\pi:W\to\Gamma$ be a surjective group homomorphism, $W$ a
topological group and $N=\ker\pi$. Suppose $W$ acts on a Hausdorff
abelian group $A$ through $\Gamma$. Let $S\subseteq N$ generate a
dense subgroup together with $[N,N]$. A continuous cocycle $z$ on $W$
has coboundary value at each $g\in S$, with the witness allowed to
depend on $g$, if and only if it descends to a unique cocycle $d$ on
$\Gamma$. The descent satisfies $d(\pi g)=z(g)$, and the two classes
are neutral simultaneously. For the finite Galois quotient with its
discrete topology, continuity on the quotient is automatic.

## The permutation action

In Lemma 8.2, p. 127, after inflation one needs to detect triviality
for the dual of a maximal torus in a general linear group. The
permutation description of the dual torus is an input here. Suppose
$e:A\simeq(\mathbb C^\times)^X$ is a group isomorphism with
$e({}^ga)_i=e(a)_{g^{-1}i}$. Take a set $R\subseteq\Gamma$ meeting
every conjugacy class, as for the Frobenius representatives in that
argument. For a cocycle $z$ on $\Gamma$ the following are equivalent.

* For each $g\in R$ there exists $a$ such that $z(g)=a^{-1}\,{}^ga$.
* For every $g\in R$ and every $i$ fixed by $g$, $e(z(g))_i=1$.
* The class of $z$ is neutral, so a single $a$ works for the whole group.

This version allows several orbits of coordinates. The density and
conjugacy hypotheses are stated separately. The statement does not
prove the arithmetic equidistribution results, the adelic duality
identification of the closure quotient or the reduction to maximal tori.
