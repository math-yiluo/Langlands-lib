# Ordinary Shalika germs on geometric distributions

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.2.1, pp. 259–260 and II.2.2, p. 261, reformulate Shalika germs as
linear maps on distributions near a semisimple class or a finite union of
classes. These definitions implement that formulation in the test quotient
`A.Q` of `Langlands.Endoscopy.SimultaneousTransfer.Tests`. Its evaluations
`A.eval` are the regular orbital distributions in the chosen Haar coordinates.
The dual `Dist A` uses the corresponding dual measure coordinates. In the
$\omega$-equivariant application the quotient and evaluations already include
$\omega$. There is no extra discriminant or measure factor in the germ map.

## The neighborhood filter

The invariant $p$ sends regular indices to a class space $Y$. In the group
application its neighborhoods must represent the invariant neighborhoods
saturated under passage to the semisimple part used in II.2.1, with the
clopen ones cofinal. For a set $U$ of classes `supportedOn A p U` is the
sum of the `geometricAt` subspaces for the classes in $U$, as defined via
`OrbitalGerm.geometric` and `classFilter`. Each summand is the annihilator
of tests whose regular evaluations vanish near that class.

`regularNear` pulls the neighborhood filter of $C\subseteq Y$ back along $p$.
`nearClasses` takes as a basis the **entire subspaces** `supportedOn A p U`
for neighborhoods $U$ of $C$. Thus a statement about a nearby distribution
holds simultaneously for all finite sums of local distributions in some $U$.

`LinearGerm` consists of germs for this filter represented by complex-linear
maps. `germOf` takes the germ of a representative. Using the full dual as the
ambient domain gives the same equivalence as the pairs in II.2.1. Indeed a
linear map on a neighborhood subspace extends to the full space by choosing a
complement, and two extensions agree on the original subspace.

## Ordinary projection

`ShalikaRepresentative` requires range in the dual of the local test quotient
at $C$ and the equation

$$
(g\delta)(f)=\delta(f) \quad\text{for }\delta\text{ sufficiently close to }C
$$

for each test $f$. The neighborhood may depend on $f$. `IsOrdinaryShalika`
requires one such representative of the germ. `shalikaProjection` chooses a
linear section $s$ of the quotient $q$ by the tests vanishing near $C$ and
uses the transpose of $s\circ q$. Its germ `ordinaryShalika` implements the
local duality construction. For a finite set of classes the range requirement
recovers the sum of the individual local duals, as in `OrdinaryShalikaLaws`.
