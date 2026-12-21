# Integral lattice classes and their logarithmic germs

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), II.3.1, printed pp. 276–279, define the index set
$\mathcal J_{\widetilde M}^{\widetilde G}$, the lattices $R_J$, the root
selection for $G_J$ and the spaces $U_J$. The source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

## Indexing by lattices

Choose a basis of the character lattice of the split component
$A_{\widetilde M}$ with finite index type `I`. The inputs for II.3.1 are
$S=\Sigma(A_{\widetilde M})\subseteq\mathbb Z^I$ and
$n=a_{\widetilde M}-a_{\widetilde G}$. `classes S n` takes each length
$n$ list $\alpha$ of members of $S$ linearly independent over $\mathbb R$
(`LogGerm.Permitted`) to its `lattice`, the **integral** span of its
entries. The resulting finite set has one index for each equivalence
class because equality of these spans is precisely the equivalence relation
on p. 276. Throughout, `J` denotes $R_J$ itself. Neither a permutation nor
replacing a root by its negative changes the span. The specified length
allows the index set to be empty when the given roots have insufficient
rank, as occurs for the modified systems of II.3.4, p. 284.

`absoluteRootsIn` implements the test $\beta|_{A_{\widetilde M}}\in R_J$
on the absolute roots, retaining the roots of $M$. `rootsIn` selects
$S\cap R_J$ on the relative side. These operations take the restriction
map or the relative coordinates as input. They do not construct a reductive
group with those roots.

## Germs

Use `LogGerm.Torus F I`, the points $(F^\times)^I$. In the intended
application $F$ is non-archimedean local of characteristic zero. The
definitions also make sense in positive characteristic. With the
residue-normalized absolute value $|\varpi|_F=q^{-1}$, `representatives`
is the complex span of the functions

$$
 u_\alpha(a)=\prod_{i=1}^n\log|\alpha_i(a)-\alpha_i(a)^{-1}|_F,
 \qquad \alpha_i(a)=\prod_{j\in I}a_j^{\alpha_{ij}},
 \qquad \operatorname{lattice}(\alpha)=J.
$$

This uses `LogGerm.monomial` on the whole torus, with the total value of
`Real.log` at zero. `germ` takes the quotient by equality in the filter
`atOne`, the infimum of the neighborhood filter at one and the almost
everywhere filter for Borel Haar measure. Thus representatives can differ
on a Haar-null subset of some neighborhood. The choice of a scalar for Haar
measure does not affect null sets. This filter does not refer to the set
of roots and is the same for all intermediate Levi spaces on this torus.

`U F S n J` is the image of `representatives` under `germ`. It is a
subspace of one common space of germs, allowing relations such as the
one on p. 277 for $\mathrm{SO}(5)$. At $n=0$ there is one list, with
zero lattice and product $1$, giving the constant germs. These definitions
use integral characters. The exponential evaluation of rescaled roots in
II.3.3, p. 282, requires a separate comparison.
