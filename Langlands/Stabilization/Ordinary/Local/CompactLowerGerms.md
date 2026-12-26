# From compact lower expansions to almost compact corrections

`CompactLowerGermsStatement` concerns the almost compact test arguments in
[InvariantGermRecursion](InvariantGermRecursion.md). Arthur, *The invariant
trace formula I. Local theory*, §2, pp. 332–334, uses lower expansions in
the defining subtraction. Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.6, pp. 197–198, discusses extension to the
almost compact quotient. Their II.1.7(1), p. 198, gives the pointwise
height multiplier identity motivating the height bound below. The present
assertion is a conditional finite-dimensional argument for exact lower
identities. Arthur's (2.5) itself is modulo an orbital integral.

Work over a characteristic-zero nonarchimedean local field. Keep the source
Haar measures, characters and square-root discriminant normalization on
the neutral quotients. For the source Levi $M$ of $X$ fix `InvariantInputs`
$I$, a centre $D$ on $M$, upper data $A_k$ and geometric germ inputs $u_k$.
Use the filter $N$ of equisingular distributions near $D$. For each lower
index $l$ of $I$ let $O_l$ be the orbital chart on its intermediate Levi.
Write $W_{kj}$ for the corresponding chart for index $j$ of $A_k$.
Denote the inclusion of compact classes by $e$ and extraction of the
compact component at height $y$ by $c_y$, with chart understood.

## Compact data

`CompactLowerExpansions` uses maps $p_k$ taking index $j$ to an index $l$
with the same ambient chart image. For $p_k(j)=l$ it uses linear maps
$B_{lkj}$ on compact orbital classes from $O_l$ to $W_{kj}$ and maps
$r_{lkj}$ on heights in the opposite direction. Values for unmatched
indices are immaterial. Assume the following compatibility for every
ambient compact $f$, compact class $q$ on $O_l$ and height $y$ of $W_{kj}$.

$$ c_{r_{lkj}(y)}(e q)=c_{r_{lkj}(y)}(\phi_l f)
 \quad\Longrightarrow\quad
 c_y(e B_{lkj}q)=c_y(\phi_{k,j}f). $$

For each $l,q$ assume the following exact identity eventually on geometric
$x$ along $N$, using the lower rows of $I$ and $A_k$ respectively.

$$ I^l(x)(e q)=\sum_k\sum_{j:p_k(j)=l} I_k^j(u_k x)(e B_{lkj}q). $$

## Height and support assumptions

For each $l$ one finite set of heights must control $I^l(x)$ on a single
neighbourhood along $N$ for geometric $x$. This means it kills every
almost compact class with zero components on that set. This uniformity
is additional to the individual finite component property in the input
records. For each $k$ require $u_k x$ eventually to lie in the distribution
space at some fixed `GermCentre` on the intermediate Levi for $k$.

Under these hypotheses the conclusion is `LowerGermRecursion`. In the
last display replace $e q$ by $\phi_l f$ and $e B_{lkj}q$ by $\phi_{k,j}f$.
The neighbourhood may depend on $l$ and $f$. This supplies the lower
identity for the subtraction, leaving the compact expansions, height
bounds, support and chart compatibility as explicit inputs.
