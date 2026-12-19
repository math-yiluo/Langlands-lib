# Fixed hyperspecial cosets over the completed maximal unramified extension

This module states, and does not prove, `IntegralFixedCosetCompletedStatement`
(namespace `Langlands.Endoscopy.Weighted`). It is the fixed-coset assertion of
`IntegralFixedCosetStatement` (module `IntegralFixedCoset`) after extending
scalars from $F$ to the completion $L$ of its maximal unramified extension, and
it is the first step of Waldspurger's proof of Lemma 5.7(i).

## Statement

The data and hypotheses are exactly those of `IntegralFixedCosetStatement`:
$F$ is a characteristic-zero nonarchimedean local field with residue
characteristic $p$, $G$ a connected reductive group over $F$ satisfying
`WaldspurgerGroupBound F G`, $M$ a reductive model of $G$ over
$\mathcal O_F$, $\alpha$ an automorphism of $G$ with $\alpha^m = 1$ for some
$m > 0$ prime to $p$ that extends to an automorphism of $M$ (some
`f : M.Hom M α.asIso.hom` with `IsIso f.hom`), $i : D \to G$ a neutral
representative of the fixed subgroup (`IsConnectedFixed α i`), $j$ the induced
map on rational points, and `e : N.Hom M i` a model homomorphism from a
reductive model $N$ of $D$ such that `e.hom` is a closed subgroup and
$N(\mathcal O_F) = j^{-1}(M(\mathcal O_F))$.

Let $L$ be `CompletedField F`, the metric completion of the inertia fixed
field, that is of the maximal unramified extension of $F$ inside a separable
closure (module `Langlands.Galois.Local.SeparableUnramifiedNormedCompletion`),
with the valuation relation `completedValuativeRel` given by its norm (module
`Langlands.Galois.Local.SeparableUnramifiedCompletedValuation`), and
$\mathcal O_L$ its integer ring. Write $G_L$ and
$D_L$ for the base changes (`baseChanged F L G`, `baseChanged F L D`),
$j_L$ and $\alpha_L$ for the maps on $L$-points induced by the base changes of
$i$ and of $\alpha$ along `baseMap F L`, and $M(\mathcal O_L)$ for the integral
points of `M.baseChangeValued L`, the base change of $M$ along
$\mathcal O_F \to \mathcal O_L$ (module
`Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent`).

Then every $x \in G(L)$ with $x^{-1}\alpha_L(x) \in M(\mathcal O_L)$ can be
written $x = j_L(d)\,k$ with $d \in D(L)$ and $k \in M(\mathcal O_L)$.

The statement concerns all $x \in G(L)$, not only the points coming from
$G(F)$. The hypotheses `WaldspurgerGroupBound F G` and
$N(\mathcal O_F) = j^{-1}(M(\mathcal O_F))$ are carried over from
`IntegralFixedCosetStatement` so that the two statements have the same
hypotheses; the module `IntegralFixedCosetDescent` states that this statement
implies `IntegralFixedCosetStatement`.

## Source

J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales*, manuscript dated 15 May 2006, source
`waldspurger-endoscopie-tordue-2006-manuscript`, proof of Lemma 5.7(i)
(p. 66). Its step (1) shows that every point $x$ of $G$ over an algebraic
closure of $F$ with $x^{-1}\eta x \in \tilde K(\mathfrak o)$ lies in
$G_\eta K(\mathfrak o^{nr})$, where $\mathfrak o^{nr}$ is the integer ring of
the maximal unramified extension $F^{nr}$, and deduces that every
$x \in G(F)$ with $x^{-1}\eta x \in \tilde K(\mathfrak o)$ lies in
$G_\eta(F^{nr}) K(\mathfrak o^{nr})$. Here $\alpha$ plays the role of
conjugation by $\eta$, as in the module `IntegralFixed`.

The statement is a derived formulation of this step, which the manuscript does
not single out as a separate lemma. It differs from the manuscript's step in
three respects.

- It is formulated over the completion $L$ of $F^{nr}$ instead of $F^{nr}$.
  The manuscript's descent step applies its Lemma 4.2(i) (p. 46), which is
  stated over the completion $\mathcal O^{nr}$ of $\mathfrak o^{nr}$.
- The points $x$ range over $G(L)$, and the factor $d$ is an $L$-point of $D$,
  as in the manuscript's deduction for $x \in G(F)$, where the factor lies in
  $G_\eta(F^{nr})$.
- The hypothesis $x^{-1}\alpha_L(x) \in M(\mathcal O_L)$ only asks for
  integrality over $\mathcal O_L$, whereas the manuscript's hypothesis
  $x^{-1}\eta x \in \tilde K(\mathfrak o)$ asks for integrality over
  $\mathfrak o$. For the $L$-points coming from $G(F)$, which are the ones the
  descent to $F$ uses, the two hypotheses agree, because an $F$-point of $G$
  whose image in $G(L)$ lies in $M(\mathcal O_L)$ lies in $M(\mathcal O_F)$
  (`Langlands.GroupScheme.IntegralModel.mem_integralPoints_rationalExtend_iff_valued`,
  module `Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent`).
