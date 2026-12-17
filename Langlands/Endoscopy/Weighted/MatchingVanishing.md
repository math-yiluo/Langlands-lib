# Vanishing of the transferred sum for noncompact or unmatched parameters

`Langlands.Endoscopy.Weighted.MatchingVanishingStatement` states the two
cases in which W4 finds the endoscopic weighted orbital integral
$r^{\tilde G,\omega}_{M'}(\gamma)$ to be zero before any descent: assertion
(1) of §5.1, p. 147 ($\gamma$ not compact), and the first paragraph of the
proof of the proposition of §5.4, p. 152 (no diagram). The sum is the
Library's [`transferredRegularSum`](RegularSupport.md); the two facts the
source quotes from its reference [9] are hypotheses.

## The statement

Let `B : TwistedSpace G X` be a group acting on a twisted space by
`TwistedSpace.conj` $g\cdot x=g^{-1}xg$, let $M\le G$, let `locus` be a
subset of $X$ and let $\delta:R\to X$, with $R$ finite, satisfy
`MatchingRepresentatives B M locus δ` (each $\delta_r$ lies in the locus,
every point of the locus is $M$-conjugate to some $\delta_r$, and distinct
$r$ give distinct $M$-classes). Let `connected`, $\Delta$ and $J$ be the
remaining data of the sum
$$
  T=\sum_{r\in R}\frac{\Delta_r J_r}
    {[\,Z_G(\delta_r):G_{\delta_r}\,]},
$$
where $Z_G(\delta_r)$ is `B.centralizer (δ r)` and $G_{\delta_r}$ is
`connected r`. Let `unit` $=\tilde K$ and `compact` be subsets of $X$ and
let `γCompact` and `diagram` be propositions. Assume:

1. $\tilde K$ consists of compact elements;
2. compactness is invariant under conjugation: if $g^{-1}xg$ is compact,
   so is $x$;
3. $J_r=0$ whenever the $G$-conjugacy class of $\delta_r$ does not meet
   $\tilde K$;
4. if some element of the locus is compact, then `γCompact` holds;
5. if the locus is nonempty, then `diagram` holds.

Then $T=0$ if `γCompact` fails, and $T=0$ if `diagram` fails.

## Source and application

The source is J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), `waldspurger-2009-twisted-weighted-fl`.
By §2.8 (1), p. 128,
$r^{\tilde G,\omega}_{M'}(\gamma)=\sum_{\delta}\Delta(\gamma,\delta)
r^{\tilde G,\omega}_{\tilde M,\tilde K}(\delta)$, the sum over the
$M(F)$-conjugacy classes of $\tilde M(F)$, and the transfer factor
vanishes off the set $\mathcal D$ of matching pairs of §2.7. The locus is
the set of $\delta\in\tilde M(F)$ with $(\gamma,\delta)\in\mathcal D$, and
$J_r$ is the weighted orbital integral
$r^{\tilde G,\omega}_{\tilde M,\tilde K}(\delta_r)$ of §2.4 with the
Library's normalization (see [`RegularSupport`](RegularSupport.md)); it
integrates the characteristic function of $\tilde K$ over the
$G(F)$-conjugacy class of $\delta_r$, which gives hypothesis 3. Hypotheses
1 and 2 hold for the twisted hyperspecial coset $\tilde K$ of §2.1 and the
compact elements of $\tilde G(F)$.

* **§5.1 (1).** `γCompact` is "$\gamma$ is compact". Hypothesis 4 is the
  part of Lemma 5.7 (i) of [9] (J.-L. Waldspurger, *L'endoscopie tordue
  n'est pas si tordue*, Mem. Amer. Math. Soc. 194 (2008), no. 908) that
  the source uses: if $\gamma$ matches $\delta$, then $\gamma$ is compact
  if and only if $\delta$ is. In the 2006 manuscript of [9]
  (`waldspurger-endoscopie-tordue-2006-manuscript`) this is Lemma 5.9 (i),
  p. 69. The source's argument is the first conclusion: if $\gamma$ is
  not compact, every element of the locus is noncompact, its
  $G(F)$-class cannot meet $\tilde K$, and
  $r^{\tilde G,\omega}_{M'}(\gamma)=0$.
* **Empty case of §5.4.** `diagram` is "there is a diagram joining
  $\epsilon$ to an element of $\tilde M(F)$", where
  $\gamma=\exp(Y)\epsilon$ is the decomposition of §5.1. Hypothesis 5 is
  the contrapositive of Lemma 3.2 of [9] (Lemma 3.2 of the manuscript,
  p. 26), applied as in the source with $V$ the set of topologically
  nilpotent elements of $\mathfrak m'_\epsilon(F)$: if no diagram
  exists, no pair $(\gamma,\delta)$ lies in $\mathcal D$. The second
  conclusion is the source's "$r^{\tilde G,\omega}_{M'}(\gamma)=0$ par
  définition".

In the second case the hypotheses already force $R$ to be empty. Verifying
hypotheses 1–5 for the actual groups, compact elements, transfer factors
and orbital integrals is separate from this statement.
