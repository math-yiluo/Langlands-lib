# Specialization and the character estimates for a projective action

`GeometricRowEstimateStatement` is a conditional geometric reduction of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Propositions 7.2.2–3
and 7.3.2. It follows the choice of points and the induction in §7.7
(pp. 127–131), retaining the comparison between different supports as an
explicit hypothesis. The passage to the chosen character uses the same
character in perverse and top ordinary cohomology as on p. 114.

Work over an algebraic closure $K$ of a finite field, with $\ell$ distinct
from the characteristic. Let $S$ be irreducible, topologically Noetherian,
separated of finite type over $K$, of dimension $s$. Take a projective
surjection $Y\to S$ with pure $d$-dimensional fibres and a smooth,
quasi-compact, separated commutative group scheme $P\to S$ of relative
dimension $d$ acting with affine stabilizers. Fix the two projections of a
fibre product $Z=P\times_S Y$. Write $A$ for the unshifted compact direct
image of the constant object on $Y$.

There are two further geometric hypotheses.

* For any abelian variety of dimension $e\le d$ over $K$ and any ample
  line bundle on it, assume there is a trivialization of the coefficient
  twist giving a nonzero $e$-th cup power of the first Chern class.
* At each $K$-point of $S$, `StrictCapComparison` requires a factorization
  through a strictly henselian local scheme with Noetherian underlying
  space, the given point mapping to its closed point. Require both fibre
  functor comparisons along this factorization. The map to $S$ must be an
  open immersion or preserve the perverse heart and simple boundary.

The projection and action squares give a geometric automorphism of the
pullback of $A$ to $P$. Given a middle cut, a finite abelian group and a
character $\kappa$, take operators on $A$ commuting after pullback with
that automorphism and inducing the specified group actions on all
perverse degrees and on ordinary degree $2d$. Require splitting of the
maps presenting simple subquotients of the perverse degrees, vanishing of
the truncation connecting maps in `VanishingSteps`, equivariant reflection
about $s+d$ and ordinary vanishing above $2d$.

One retract $C$ realizes the $\kappa$-pieces simultaneously. For each
open $W$, `GeometricCharacterRows` gives a perverse sum and a partition
by exact support. For each occurring support $Z_i$ meeting $W$, one may
choose a rational closed point $y_i$ in $Z_i\cap W$ in any specified
neighbourhood of the generic point. Its affine dimension $\delta_i$ is
the minimum on all of $Z_i$. The row in ordinary degree $-\dim Z_i$ of
its own perverse summands detects the occurrence degrees there.

The generators at $y_i$ form the degree-one homology $V_i$ of an abelian
variety of dimension $d-\delta_i$, with rank $2(d-\delta_i)$. Their
exterior algebra acts freely on the total stalks of $A$ and $C$. The
ambient action has the product presentation and equivariant local lifts
for the operators and character scalars. Both retract maps intertwine the
actions. In the chosen coordinates the induced actions on rows are the
corresponding diagonal blocks and lower perverse degree by one.

Assume `HasRowSpecialization` for these actions for each strict inclusion
$Z_i\subsetneq Z_t$, from the distinguished row at $y_t$ to all rows of
the $Z_t$ summands at $y_i$. Then every distinguished row is free, and
`CharacterRowBounds` gives amplitude at least $2(d-\delta_i)$ and
codimension at most $\delta_i$. At equality a nonzero closed pushforward
of a locally free sheaf splits off the ordinary $\kappa$-piece in degree
$2d$ on some open meeting $Z_i$.

The specialization input includes the split injection and equivariant
transport needed for Proposition 7.7.4. Deriving it from polarizability
and the geometric cap product, as well as comparing the arithmetic
image with $A$, lies outside the implication. No global $\delta$-regularity
is assumed.
