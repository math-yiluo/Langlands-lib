# Interpolation of normalized twisted orbital integrals

`orbitalInterpolation` proves [OrbitalInterpolationStatement](RegularTests.md).
For the given convergent source over a nonarchimedean local field, write
$I_i$ for `Source.normalized` at the strongly regular point $p_i$.
Given finitely many pairwise nonconjugate $p_i$ in an open set $U$ and
complex numbers $b_i$, we construct one Schwartz–Bruhat function supported
in $U$ with $I_i(f)=b_i$ for every index. We use the assumed properness of
each orbit map, triviality of the character on each full rational centralizer,
and nonvanishing of each discriminant factor.

## A test with nonzero integral

Fix $p=p_i$. Let $H$ be the rational points of its neutral centralizer and
$\pi$ the orbit map $Hg\mapsto g^{-1}p\alpha(g)$ on $H\backslash G(F)$.
In any open neighborhood of $p$, `Source.exists_detecting_test` constructs
a test with nonzero normalized orbital integral at $p$.

First intersect the neighborhood with the open set given by
`Source.positive_near`. On the inverse image of that set,
$\operatorname{Re}\omega(g)>0$. The full centralizer hypothesis matters
here because several cosets of $H$ can map to $p$. Take a compact
neighborhood inside this intersection, then a clopen neighborhood $K$ of
$p$ inside its interior. These choices use local compactness and the
clopen basis of the totally disconnected Hausdorff space of rational
points. As a closed subset of the compact neighborhood, $K$ is compact.
Its indicator $1_K$ therefore belongs to the Schwartz–Bruhat space.

The integrand $W(Hg)=\omega(g)1_K(\pi(Hg))$ has strictly positive real
part on $\pi^{-1}(K)$ and vanishes elsewhere. This preimage is open by
continuity of the proper map and contains the identity coset. It has
positive measure by `IsCompatible.isOpenPosMeasure` for the supplied
neutral quotient measure $\nu$. By `Source.Converges`, $W$ is integrable,
so `integral_pos_iff_support_of_nonneg` and `integral_re` give

$$
  0 < \int \operatorname{Re} W\,d\nu
    = \operatorname{Re}\left(\int W\,d\nu\right).
$$

Multiplication by the nonzero `sqrtDiscriminant` preserves nonvanishing.

## Separation and interpolation

For each $i$ remove from $U$ the union of the images of the other orbit
maps. This finite union is closed by properness. If $p_i$ lay in the image
for $j$, a representative of a coset above $p_i$ would conjugate $p_j$ to
$p_i$, forcing $j=i$. Thus the remaining open set contains $p_i$.
Choose the test $f_i$ just constructed in this smaller neighborhood.
For $j\ne i$, `Source.normalized_zero` gives $I_j(f_i)=0$ by evaluating
the weighted restriction on coset representatives. Consequently

$$
  f=\sum_i \frac{b_i}{I_i(f_i)} f_i
$$

vanishes outside $U$ and has the required values by linearity. The empty
sum gives the zero test. The conclusion prescribes values only on the
specified finite family.

The normalization follows Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.4, p. 34. This interpolation argument is
a derived local ingredient motivated by the regular families in I.4.12,
p. 97, (4) and the paragraph following it. The transfer isomorphism itself
is outside the scope of this theorem. The source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
