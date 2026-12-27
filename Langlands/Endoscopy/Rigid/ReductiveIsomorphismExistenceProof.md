# The reductive isomorphism of Kaletha, Theorem 4.11

`reductiveIsomorphismExistence` proves
`Langlands.Endoscopy.Rigid.ReductiveIsomorphismExistenceStatement`.
Given the local invariant, the canonical extension $u\to W$, and a Kaletha
torus family $i$, it constructs bijections
$$
 \bar Y_{+,\mathrm{tor}}(Z\to G)\;\simeq\;
 H^1_{\mathrm{ab}}(u\to W,Z\to G)
$$
that are natural for morphisms of reductive pairs and extend $i$ along
morphisms from torus pairs. The statement is from T. Kaletha, *Rigid inner
forms of real and p-adic groups*, Ann. of Math. **184** (2016), §4.7,
Theorem 4.11, pp. 587–590. The proof here constructs the inverse by
z-extensions and cocenters.

## Computing the inverse

Write $\bar G=G/Z$. The local invariant supplies characteristic zero, so the
point conditions of a valid pair give the fppf quotient by $Z$ by
[ReductiveQuotientProof](ReductiveQuotientProof.md), and the separable
closure $K$ is algebraically closed. Lift a rigid class to
$P=G\times_{\bar G} H$ for a suitable z-extension $H\to\bar G$ using
[ReductiveLift](ReductiveLift.md). The quotient of $P$ by $Z$ is $H$.
The derived groups of $P$ and $H$ are simply connected and the map between
them is an isomorphism. Passing to cocenters gives a torus pair with the
same distinguished subgroup and induces isomorphisms on the two fundamental
groups. Thus one can read the inverse torus invariant on the cocenter and
transport it to the reductive lattice of the pullback pair, as in
[CocenterInvariant](Reductive/CocenterInvariant.md). Project this lattice
class to the original pair.

[PullInvariant](Reductive/PullInvariant.md) proves that this computation is
independent of the lift and natural on rigid classes. Indeed, compatible
rigid classes have simultaneous lifts on a common refinement. Comparing
their projections through the cocenter squares reduces naturality to
that of $i$. In particular, a pair already admitting a cocenter model
has the invariant given by the direct cocenter computation.

## Descent and bijectivity

[AbelianizedInvariant](Reductive/AbelianizedInvariant.md) proves that the
result descends to a bijection `abInvariant`. The simply connected cover of
the derived group of $G$ is realized as the derived group of $P$. Hence a
witness of Kaletha's relation modifies a lift while fixing its cocenter
class. Conversely, equal cocenter classes on one pullback give equal
abelianized classes after projection, by
[CoverRelation](Reductive/CoverRelation.md).

Every lattice element lifts through some z-extension by the norm-zero
calculation in [PullLattice](Reductive/PullLattice.md). On that pullback,
[CocenterLift](Reductive/CocenterLift.md) realizes the desired cocenter
class by a rigid cocycle. The key step corrects a central lift of a section
cochain by a cochain in the simply connected derived group with a prescribed
central defect. The latter cochain is constructed using a Weyl twist and a
torus coboundary calculation in [ScDefect](Reductive/ScDefect.md).
This proves surjectivity. For injectivity, take two lifts with equal
projected lattice class. A common lattice refinement realizes this class
on a third pullback. Project a rigid realization to both initial pullbacks.
Injectivity of the lattice projections gives equality of cocenter classes
on each side, so the two abelianized classes coincide.

## The two compatibility conditions

The theorem takes the inverse of `abInvariant` for each valid object. For
naturality apply the forward invariant to the required equality. Its value
on a rigid representative is `rigidInvariant`. By `rigidInvariant_natural`
this value maps by `mapPlus`, which on the supplied representative is the
map of algebraic fundamental groups. This is the asserted target class.

For a torus, `rigidInvariant_torus` computes the invariant with the
[identity cocenter](Reductive/IdentityCocenter.md). The formula for the
projected invariant and torus naturality agree after the injective
cocenter lattice map. The invariant is therefore the inverse of $i$
followed by the lattice comparison `latticeEquiv`. Applying reductive
naturality to the given morphism from the torus pair and evaluating
`latticeEquiv_val` on the given cocharacter gives exactly the representative
in `extends_torus`.
