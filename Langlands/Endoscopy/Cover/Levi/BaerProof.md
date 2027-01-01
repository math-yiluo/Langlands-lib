# The Baer sum of two signed torus covers

`Langlands.Endoscopy.Cover.baerDecomposition` proves
[`BaerDecompositionStatement`](Baer.md). It gives the disjoint union
comparison of Kaletha, *On L-embeddings and double covers of tori over
local fields*, Remark 6.4.6, p. 1285, in the signed presentation of
Remark 3.1.3. The proof uses the specified partition $e:I\sqcup J\simeq R$
and `IsDoubleCover` for each of $A,B,D$. Neither summand needs an index,
and different indices may carry the same label.

## Orbits and products

Each inclusion commutes with Galois action and negation and preserves the
label. Its injectivity therefore identifies the stabilizer of an index,
the elements taking the index to its negative, and the corresponding
norm predicate. In particular `Piece.norm` identifies the norm signs on
all inputs. Each inclusion also preserves and reflects signed equivalence.
The two images are disjoint even up to signed equivalence and together
exhaust the indices. Thus `orbit_bijective` gives a bijection from the
disjoint union of the two signed orbit sets to the signed orbits of $D$.

`split_product` reindexes along this bijection. The representative chosen
in the union may differ from the image of the summand representative.
[`baerCoordinates`](BaerCoordinatesProof.md) gives the constancy on signed
orbits of both $a\mapsto\mathrm{normSign}_a(z_a)$ and $a\mapsto\chi_a(z_a)$
for any full lift and any `IsCharacterFamily` on $D$. Applying constancy
and substituting the coordinates of a `Joined` tuple gives both product
identities in `products`.

## Assembly and descent

Let $W$ be `Reps`, the pairs of full tuples over the same rational point,
and $P$ the corresponding pairs of cover elements. The map $f:W\to P$
induced by the two presentations is an open quotient. Indeed, the product
of the presentations is an open quotient by `baerCoordinates`, and $W$
is exactly the preimage of $P$, with its subspace topology.

`full_iff` checks the three full-lift conditions on each summand separately.
Thus `assemble` joins the coordinate functions along $e^{-1}$ and multiplies
the signs. This is a continuous homomorphism by coordinatewise multiplication
and continuity of the projections. Write $g$ for its composite with the
presentation of $D$. If a pair belongs to $\ker f$, the common base is $1$
and each sign times its norm product is $1$, by the two `IsDoubleCover`
tests. Multiplying those equalities and using the norm product formula
gives exactly the third test, so $\ker f\subseteq\ker g$. Consequently
`continuous_descent` gives a homomorphism $m:P\to D_\pm$ with $mf=g$.
It is continuous since $f$ is a quotient map.

## Kernel, inverse and uniqueness

The formula on tuples gives both base projections and
$m(i_A(a),i_B(b))=i_D(ab)$. A pair in the kernel lies over $1$, so by
exactness its two components are signs. Injectivity of $i_D$ gives
$ab=1$, and conversely such a pair maps to $1$. Every sign is its own
inverse. Thus the kernel is both the Baer anti-diagonal and the diagonal.

`separate` restricts a full tuple of $D$ to the two summands and places
its sign on the first, with sign $1$ on the second. This map is continuous
and assembly recovers the tuple. Hence $m f\,\mathrm{separate}$ equals the
surjective presentation $p_D$ of $D_\pm$. With $q$ the Baer quotient,
`quotient_equiv` uses `QuotientGroup.liftEquiv` to obtain a group
isomorphism $E$ satisfying $Eq=m$. Continuity of $E$ follows from the
quotient property of $q$. For the inverse we have

$$E^{-1}p_D=q f\,\mathrm{separate}.$$

The right side is continuous, so the quotient property of $p_D$ proves
continuity of $E^{-1}$. Now $m$ is an open quotient as the composite of
$q$ with a homeomorphism. The sign law with $b=1$ identifies the standard
kernel inclusion. Finally $qf$ is surjective, and the sign, base and all
coordinates of a joined tuple are forced. The `join` field thus determines
$E$ everywhere, which proves uniqueness of the comparison.
