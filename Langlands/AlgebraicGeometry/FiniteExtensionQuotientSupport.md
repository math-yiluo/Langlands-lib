# Finite ring extension quotients supported at a prime

Let $A\to B$ be a finite algebra map. The quotient $B/\operatorname{im}(A)$
is supported at a point $p$ if each other point has a basic neighbourhood
where the localized map is surjective. A power of the function defining
the neighbourhood moves each element of $B$ into the image of $A$.

For a module supported at $p$ alone, localization at $p$ is injective.
If a denominator killed a nonzero element, its annihilator would lie in
a maximal ideal of the support, so that denominator would belong to $p$.

Assume $A$ is Noetherian and let $C$ be the maximal-ideal completion of
$A_p$. The completion map $A_p \to C$ is faithfully flat. Tensor
associativity and injectivity of localization show that
$M \to C \otimes_A M$, $x \mapsto 1 \otimes x$, is injective when $M$ is
supported at $p$ alone. For $M = B/\operatorname{im}(A)$, if $1 \otimes b$
lies in the image of $C \to C \otimes_A B$, then $b$ comes from $A$.
[Stacks Project, Lemma 10.97.3](https://stacks.math.columbia.edu/tag/00MC)

Prime avoidance produces an element of the annihilator of the finite
quotient avoiding any specified finite family of primes outside its
support. Such an element belongs to the conductor since it multiplies
every element of the finite extension into the image of the base.
