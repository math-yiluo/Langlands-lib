# Additivity for a morphism of tori with finite kernel

`Langlands.GroupScheme.torusAdditiveInvariant` proves
`TorusAdditiveInvariantStatement`. Let $g:Z\to T$ be a morphism of tori over
a field $F$ of characteristic zero with finite scheme kernel. Assume that
$e:X^*(U)\to X^*(T)$ identifies the characters of a torus $U$ with the
kernel of $g^*$ over $\overline F$, equivariantly for every $F$-automorphism
of $\overline F$. If $w$ has values in a rational vector space and is additive
on short exact sequences of tori, then

$$
w(T)=w(Z)+w(U).
$$

The proof develops the lattice argument of `Torus.AdditiveInvariant`.
The finite scheme kernel gives a **finite cokernel** of character pullback.
The main algebraic point is that this cokernel contributes zero.

## Passing to one splitting field

`common` first splits $Z,T$ over a common finite Galois extension. It then
splits $U$ over a further finite Galois extension, embeds the resulting field
in $\overline F$ and takes the normal closure over $F$. The result is a
finite Galois subextension $L/F$ splitting all three tori.

For a torus split over $L$, `transfer` identifies its characters over $L$
with those over a larger field using base change of split characters and
the tower isomorphism. `transfer_pull` proves compatibility with restriction
along $g$. `transfer_act` uses `characterLattice.towerExtension_restrictNormal`
to compare the two actions under restriction of automorphisms. On commutative
group schemes the rational characters in the statement and the character
lattice have the same underlying additive group and action.

In `over_extension` conjugate $e$ by these identifications. Its injectivity
persists and its image is exactly the kernel of the pullback over $L$ by
compatibility with restriction. Each element of $G=\operatorname{Gal}(L/F)$
lifts to an automorphism of $\overline F$ over $F$, so the transported map
commutes with $G$.

## The contribution of the kernel

`finite_coker` applies `HomIsogeny.finite_kernel_baseChange` and
`Diagonalizable.homKernelDiagonalizableIso`. These identify the finite
kernel over $L$ with the diagonalizable group of

$$
C=X^*(Z_L)/g^*X^*(T_L).
$$

`RelativeMultiplicativeType.finite_characters_of_isFinite` shows that $C$
is finite. Indeed, its group algebra over $L$ is finite-dimensional and has
basis indexed by $C$.

`over_splitting_field` uses the canonical models of the three character
lattices with their integral $G$-actions. Naturality of the action makes
$g^*$ equivariant. The result follows from `OnTori.finite_cokernel` applied
to $X^*(U_L)\to X^*(T_L)\to X^*(Z_L)$.

The four supporting modules give the algebra behind this last step.
`AdditiveInvariant.Realization` uses Galois descent and exactness for groups
of multiplicative type to transfer $w$ to lattices.
`AdditiveInvariant.Extension` extends the resulting invariant by differences
of presenting lattices. `AdditiveInvariant.FiniteGroup` proves vanishing on
finite modules by modular Artin induction. Its cyclic case uses
`AdditiveInvariant.Commutative`, where finiteness of the ideal class group
of a number field supplies a principal power of a prime above a given
maximal ideal. These arguments use only geometry of tori, integral modules,
number fields and finite group representations.
