# Tate–Nakayama for a quadratic norm-one torus

Let $E/F$ be quadratic over a number field and let
$T=\ker(\operatorname{Res}_{E/F}\mathbb G_m\to\mathbb G_m)$ be the
[quadratic norm-one torus](QuadraticLattice.md). The ordinary case of
Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, §3.7, Theorem 3.7.3 and Corollary 3.7.4 (p. 47), leads to
an explicit description of localization for this torus.

## Local calculation

`localParity` is the indicator in $\mathbb Z/2$ of a nonidentity class in
$H^1(F_v,T)$. The following results use no global duality hypothesis.

* If $E$ embeds over $F$ into $F_v$, every class is trivial (`local_trivial`).
* Otherwise `localParity_bijective` identifies the two classes with
  $\mathbb Z/2$. In particular, at every place the indicator is injective.

Indeed `ordinaryLocalCoordinates` applies local Tate–Nakayama, identifies
the coinvariants with the quotient for the identity isogeny and transports
back to the global lattice at the chosen position. This equivalence sends
the identity to zero. By [SignParity](SignParity.md), parity on its target
is injective. Therefore its value is zero on the identity and one on the
other class if one exists (`localParity_eq`). The split-place criterion
from `QuadraticLattice` decides which case holds.

## Global calculation

Assume `CanonicalClassStatement` and `TorusDualityStatement`, and use place
embeddings with an admissible tower. `globalParity` takes a class in
$H^1(F,T)$ to the indicators of its ordinary localizations. By
[ordinary duality](OrdinaryDuality.md), the normalized global isomorphism
$N$ satisfies

$$
\operatorname{globalParity}(N(x))_v=\operatorname{parity}(l_v(x)).
$$

In Lean this is `parity_formula`, using `ordinaryLocalCoordinates_eq` and
the local identity above. Some position has a stabilizer element acting by
negation. Thus [ParityImage](ParityImage.md) applies to this sign lattice.
Surjectivity of $N$ transfers the necessary parity conditions to every
global class (`allowed_globalParity`), and existence and uniqueness on
the lattice give `globalParity_iff` and `globalParity_injective`.

Explicitly, the classes correspond to families of elements of
$\mathbb Z/2$ vanishing at split places, supported on a finite set and
summing to zero (`Allowed`). Equivalently the nontrivial localizations form
a finite even set of nonsplit places. By local injectivity the same
condition on the indicators of any prescribed family of local classes is
equivalent to the existence of a unique global class realizing that family
(`localization_iff`).
