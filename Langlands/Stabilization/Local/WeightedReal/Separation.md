# Separation of real logarithmic germs in a fixed lattice

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.3, printed pp. 499–502 (PDF pp. 526–529), carries the
definitions of II.3.1 over to the real field and gives a new proof of
the separation lemma. `SeparationStatement` states the analytic lemma
in split coordinates, including the two variants on p. 502.

## Coordinates and the lattice class

Take a basis indexed by `I` of the character lattice of the split torus
$A_{\tilde M}$. Write $a=\exp H$ near the identity and take the coordinates
of $H$ dual to this basis. In the ordinary case use $s=1$, let $S$ consist
of the roots in $G$ in these coordinates, and set
$n=a_{\tilde M}-a_{\tilde G}$. Properness gives $n>0$.
The analytic statement allows any finite set $S$ of nonzero integral
vectors and any positive length $n$.

In the notation of `pairing`, write
$x_\alpha(H)=s\sum_i\alpha_iH_i$. Thus the character on the identity
component has value $\exp x_\alpha(H)$. `Permitted` requires a list of
$n$ elements of $S$ independent over $\mathbb R$. The common definitions
`Weighted.Expansions.lattice` and `classes` index the lists by their
**integral** spans $J$. The same index is used for all summands of a germ.

For the variants take the modified roots in $\Sigma(A_M,B)$ or
$\Sigma(A_M,B_\eta)$ on p. 502. Choose a common positive denominator
$N$ for their rational coordinates, take $S$ to be the resulting
integral vectors, and use $s=1/N$. Multiplication by $N$ preserves
independence and identifies the original integral spans with the spans
of the new vectors, preserving equality of spans in both directions.
`pairing` then evaluates the original forms. The statement permits every
nonzero common scale. It makes no assertion about how the root systems
arise from groups.

## The conclusion concerns actual germs

For a list $\boldsymbol\alpha$ the function `monomial` is

$$
H\longmapsto
\prod_{j=1}^{n}\log
\left|\exp x_{\alpha_j}(H)-\exp(-x_{\alpha_j}(H))\right|.
$$

`representatives` takes the complex span for one class. `U` maps this span
to germs for `atIdentity`, the infimum of the neighborhood filter at zero
and the almost everywhere filter of Euclidean volume. Equality means
equality almost everywhere in some neighborhood. This is the measure
class in the exponential chart of the split torus. Values chosen for
the logarithm on the finitely many root hyperplanes are immaterial.
Signs and permutations of the list give the same product, so the span
can use all lists without choosing representatives of sign classes.

`EquivalentToConstant` requires a single $r>0$ such that for each $C>0$
there is a $B>0$ and, sufficiently close to zero in `domain`,

$$
|u(H)-z|\le B\|H\|^r,\qquad
\text{where }\ |\exp x_\alpha(H)-1|>C\|H\|
\quad(\alpha\in S).
$$

The bound and neighborhood may depend on $C$. The Euclidean norm is
one choice of the norm on the Lie algebra. Equivalence of norms changes
the constants in the domain and estimate and leaves the condition
unchanged. The statement quantifies over representatives $u$ whose germ
belongs to `U`, imposing the estimate on the given representative.
On each open domain a logarithmic representative is continuous, so
an almost everywhere bound there extends to every point there by full
support of volume. The conclusion is that the germ of $u$ is zero and
$z=0$. The hypothesis $n>0$ excludes the empty product, which is $1$.
