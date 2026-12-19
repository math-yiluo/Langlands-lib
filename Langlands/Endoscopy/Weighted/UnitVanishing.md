# The unit integral off the conjugates of the twisted unit

`Langlands.Endoscopy.Weighted.UnitIntegralVanishingStatement` states three
facts about a twisted compact open unit and its group integral
[`twistedUnitIntegral`](TwistedUnitIntegral.md). Together they give the
sentence of W4 §5.1, p. 147, "La classe de conjugaison par $G(F)$ d'un
élément non compact de $\tilde M(F)$ ne peut pas couper $\tilde K$", and
apply it to the [transferred sum](RegularSupport.md): assertion (1) of §5.1
and the empty case in the first paragraph of the proof of the proposition
of §5.4, p. 152, for this integral.

## The statement

Let `B : TwistedSpace G X` be a [twisted space](../TwistedSpace.md), with
conjugation `TwistedSpace.conj` $g\cdot x=g^{-1}xg$, and let
`U : TwistedUnit B` be a compact open subgroup $K$ with a point $b$ (the
origin) such that $Kb=bK$. Write $\tilde K=Kb$, the set
`(fun k => B.left k U.origin) '' U.K`. Let $i:G\to H$ and $j:X\to H$ map
into a Hausdorff topological group $H$. When they form a
[`TwistedRealization`](TwistedJordan.md) ($i$ a closed embedding,
$j(gx)=i(g)j(x)$ and $j(xg)=j(x)i(g)$), a point $x$ is *compact* when
`IsCompactElement (j x)` holds: the closure of the cyclic group generated
by $j(x)$ is compact. Fix the data of the weight (`roots`, `a`, `height`)
and a character $\omega$ of $G$.

1. **Support.** Let $\delta\in X$, let $H'\le Z_G(\delta)$ with a measure
   $\nu$ on $H'\backslash G$, let $\sigma$ be any linear automorphism of a
   finite-dimensional $F$-space, and let $\omega$ and the weight be
   invariant under $H'$ as `twistedUnitIntegral` requires. If
   $g^{-1}\delta g\notin\tilde K$ for every $g\in G$, then
   $$
     |D(\sigma)|_F^{1/2}\int_{H'\backslash G}
       \mathbf 1_{\tilde K}(x^{-1}\delta x)\,\omega(x)\,v(x)\,d\nu(x)=0 .
   $$
2. **Compactness.** For a realization, $g^{-1}xg$ is compact if and only if
   $x$ is; and if the origin $b$ is compact, every point $kb$ of $\tilde K$
   is compact.
3. **The transferred sum.** Let $Q$ be finite and let $\delta:Q\to X$
   satisfy `MatchingRepresentatives B M locus δ` for a subgroup $M$ and a
   subset `locus` of $X$. For each $q$ let $\sigma_q$, a subgroup
   `connected q` $\le Z_G(\delta_q)$ and a quotient measure $\nu_q$ be given,
   with the invariance conditions, and let $J_q$ be the unit integral at
   $\delta_q$ with these data. Let `γCompact` and `diagram` be propositions.
   Assume that $(i,j)$ is a realization, that the origin $b$ is compact,
   that a compact element of the locus forces `γCompact`, and that a
   nonempty locus forces `diagram`. Then for every $\Delta:Q\to\mathbb C$,
   $$
     \sum_{q\in Q}\frac{\Delta_q J_q}{[\,Z_G(\delta_q):G_{\delta_q}\,]}=0
   $$
   if `γCompact` fails, and also if `diagram` fails. Here
   $G_{\delta_q}$ is `connected q` and the sum is `transferredRegularSum`.

Assertion 1 holds for every discriminant argument $\sigma$, subgroup $H'$
and measure $\nu$, because the integrand is identically zero.

## Source and application

The source is J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), `waldspurger-2009-twisted-weighted-fl`.
In §2.4, pp. 122–123, $r^{\tilde G,\omega}_{\tilde M,\tilde K}(\delta)$
integrates the characteristic function of the twisted hyperspecial coset
$\tilde K$ over the $G(F)$-conjugacy class of $\delta$, against the weight
$v_{\tilde M}$ and the character $\omega$; `twistedUnitIntegral` is this
integral before division by the component index. By §2.8 (1), p. 128,
$r^{\tilde G,\omega}_{M'}(\gamma)=\sum_\delta\Delta(\gamma,\delta)
r^{\tilde G,\omega}_{\tilde M,\tilde K}(\delta)$ over the $M(F)$-classes
of the matching locus; this is the transferred sum of assertion 3.

Compactness follows §5.2 of the source's reference [9] (J.-L. Waldspurger,
*L'endoscopie tordue n'est pas si tordue*, Mem. Amer. Math. Soc. 194
(2008), no. 908; pp. 55–56 of its 2006 manuscript,
`waldspurger-endoscopie-tordue-2006-manuscript`): $x\in\tilde G(F)$ is
compact when the closure of $\{x^n\}$ is compact in $G^+(E)$, where
$G^+=G\rtimes\Theta^*$ and $E$ is a finite unramified extension; $j$
plays the role of the inclusion of $\tilde G(F)$ in $G^+(E)$. The
source's sentence uses that the elements of $\tilde K$ are compact;
assertion 2 reduces this to the compactness of the origin, which is the
hypothesis of assertion 3.

* **§5.1 (1), p. 147.** `γCompact` is "$\gamma$ is compact". The
  hypothesis on compact elements of the locus is the part of Lemma 5.7 (i)
  of [9] that the source uses: if $\gamma$ matches $\delta$, then $\gamma$
  is compact if and only if $\delta$ is (Lemma 5.9 (i), p. 69, of the
  manuscript). If $\gamma$ is not compact, no $\delta_q$ is compact; by
  assertion 2 no conjugate of $\delta_q$ lies in $\tilde K$, and
  assertion 1 kills every term.
* **Empty case, §5.4, p. 152.** `diagram` is "there is a diagram joining
  $\epsilon$ to an element of $\tilde M(F)$", for the decomposition
  $\gamma=\exp(Y)\epsilon$ of §5.1. The hypothesis on a nonempty locus is
  the contrapositive of Lemma 3.2 of [9] (manuscript p. 26). Without a
  diagram the locus is empty, so $Q$ is empty and the sum is zero.

The integral, the coset $\tilde K$, the compactness predicate and the
support and compactness arguments are those of the Library's definitions;
the matching locus is an arbitrary set, and the two hypotheses on it are
the inputs from [9].
