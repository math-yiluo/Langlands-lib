# Proof of the finite basis calculation

`basisSumLaws` proves `BasisSumLawsStatement`, in the universe parameters
`u` of the local field and `v` of the real inner product space, as the
conjunction of `basisPartition`, `basisWeight_laws` and
`basisRegrouping`. The statement isolates the finite calculations in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (`moeglin-waldspurger-2016-twisted-stabilization-1`): II.3.1 on
printed pp. 276 and 278–279, and II.3.2 on printed pp. 281–282 with the
formulas (3), (5) and (6).

**Normalization.** It is that of `BasisSum`. The volume `rootVolume` is
the square root of the Gram determinant for the Euclidean inner product
on the real space $E$. The sign attached to a root $\alpha$ is that of
$\chi_\alpha(\rho_\alpha)$. The logarithmic product is
$u_B(a)=\prod_{\alpha\in B}\log|\alpha(a)-\alpha(a)^{-1}|_F$ with
$|\varpi|_F=q^{-1}$. The proof depends on none of these choices beyond
the form of the definitions. It uses that a Gram matrix is unchanged when
all vectors are negated, that `Real.sign` is odd, and that each
logarithmic product is a generator of `representatives`. The regrouping
identities hold for arbitrary real weights $b$.

## Bases and their integral spans (II.3.1, pp. 276, 278–279)

* `mem_rootBases` drops the power set condition in `rootBases`, since a
  permitted enumeration takes its values in $S$.
* The private lemma `enumeration` shows that if a permitted
  $\alpha\colon\mathrm{Fin}\,n\to(I\to\mathbb Z)$ has range $B$, then $B$
  is the image of $\alpha$ and $\alpha$ is injective. A family that is
  linearly independent over $\mathbb R$ is injective, and the real family
  determines the integral one. `card_rootBase` deduces $\#B=n$.
* `rootLattice_mem`: the span of $B$ is `lattice` of the enumeration, so
  it lies in `classes S n`. Conversely, in `nonempty_basesIn`, a class
  is `lattice` of a permitted family $\alpha\colon\mathrm{Fin}\,n\to S$,
  and the image of $\alpha$ is a base with that span. So `classes S n`
  consists of exactly those $J$ for which `basesIn S n J` is nonempty.
  This matches the description of $\mathcal J_{\tilde M}^{\tilde G}$ on
  p. 276 as classes of sets of $n$ independent roots, two sets being
  equivalent when they generate the same $\mathbb Z$-module.
* `basesIn_restrict`: let $K\le J$. Each element of a base with span $K$
  lies in that span, hence in $J$, so the base is a base of
  `rootsIn S J`. The converse forgets the filter defining `rootsIn`. This
  is the identification on p. 279 of
  $\mathcal J_{\tilde M}^{\tilde G_J}$ with the classes of
  $\mathcal J_{\tilde M}^{\tilde G}$ formed by roots of $\tilde G_J$,
  stated fiber by fiber.
* The last clause of `basisPartition` assumes that every root of $S$
  lies in the span of a base $B$. Each class is the span of some base
  $D\subseteq S$, so `Submodule.span_le` places it inside
  `rootLattice B`. Together with `rootLattice_mem`, this shows that
  `rootLattice B` is the greatest class. This is the maximal element of
  p. 278, under the hypothesis that such a base is given.

## Signed volumes (II.3.2, pp. 281–282)

* `basisWeight_empty`: the Gram matrix of the empty family has
  determinant one, its square root is one, and the empty product of signs
  is one. This is the convention on p. 282 for $\tilde L=\tilde M$.
* In `basisWeight_laws`, suppose $\rho_\alpha=0$ for some $\alpha\in B$.
  Then $\chi_\alpha(\rho_\alpha)=0$ has sign zero, the product of signs
  vanishes, and so does the weight. This matches the convention
  $m(\alpha,\gamma)=\operatorname{sgn}(\alpha,\gamma)=0$ on p. 281. The
  zero comes from the sign factor, and the proof does not use that the
  Gram determinant also vanishes.
* `basisWeight_neg`: the Gram matrix of $-\rho$ equals that of $\rho$, so
  the volumes agree. Each $\chi_\alpha$ is linear, and
  $\operatorname{sign}(-x)=-\operatorname{sign}(x)$ holds also at
  $x=0$. So each of the $\#B$ sign factors changes sign, and
  $b_{-\rho}(B)=(-1)^{\#B}b_\rho(B)$, where $b_\rho$ is
  `basisWeight χ ρ`.

## Sums (II.3.1, p. 276; II.3.2, pp. 281–282)

* `basisProduct_mem`: let $B$ be in `basesIn S n J` with enumeration
  $\alpha$. Reindexing along the injective $\alpha$ with
  `Finset.prod_image` gives `basisProduct F B = monomial α`, and
  `lattice α = rootLattice B = J`. So the product is a generator of
  `representatives F S n J`.
* `classSum_mem`: a $\mathbb C$-linear combination of generators stays in
  their span. Since `U F S n J` is the image of `representatives` under
  `germ`, the germs of `classSum` and of
  `inverseClassSum = (-1) ^ n • classSum` lie in `U F S n J`.
* `sum_classSum` applies `Finset.sum_fiberwise_of_maps_to` to
  `rootLattice` from `rootBases S n` to `classes S n`. The full sum
  thereby splits into the class sums, just as the expression for
  $r_{\tilde M}^{\tilde L}(\gamma,a)$ on p. 282 splits into the sums (5).
* Under restriction to `rootsIn S J`, the two class sums run over the
  same finite set by `basesIn_restrict`.
* `basesIn_zero`: in rank zero the only base is the empty set, whose span
  is $\bot$. Thus `classSum F S 0 ⊥ (basisWeight χ ρ)` is the weight one
  times the empty product one, the constant function one, as in
  II.3.2(6).
* `inverseClassSum_eq`: on each fiber $\#B=n$, so `basisWeight_neg`
  gives $(-1)^n b_\rho(B)=b_{-\rho}(B)$ term by term. Pulling $(-1)^n$
  out of the finite sum yields

  $$
   (-1)^n\sum_{B\in J} b_\rho(B)u_B=\sum_{B\in J} b_{-\rho}(B)u_B .
  $$

* Summing this identity over the classes and applying `sum_classSum`
  gives
  $\sum_J\sum_{B\in J} b_{-\rho}(B)u_B=(-1)^n\sum_B b_\rho(B)u_B$. This
  relates the sign $(-1)^{a_{\tilde M}-a_{\tilde L}}$ in formula (3) on
  p. 281 to the unsigned sums (5) on p. 282.
