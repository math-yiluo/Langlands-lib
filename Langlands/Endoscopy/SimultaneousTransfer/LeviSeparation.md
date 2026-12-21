# Detection of Levi orbital classes on the ambient-regular locus

`Langlands.Endoscopy.SimultaneousTransfer.leviSeparation` proves
[`LeviSeparationStatement`](SourceRestriction.md). Let $F$ be a nonarchimedean
local field of characteristic zero. Write $P=MU$ for the parabolic in
[`LeviCoordinates`](LeviCoordinates.md), $i:M\to G$ for the inclusion and
$j(y)=i(y)z$ for the map of twisted spaces. For a test function $f$ on $M(F)$,
vanishing of the normalized Levi orbital forms at regular $y$ with $j(y)$
regular in $G$ implies vanishing at every regular $y$. The latter condition
is membership in the kernel defining the Levi orbital quotient.

The proof fixes a regular $y$ and varies it by central translations. The
algebraic construction gives regularity in $G$ outside a finite set of
parameters. The analytic argument chooses a parameter that also preserves
$f$. The private lemmas in `LeviPerturbation` implement these two steps
and compare the measures in the [source data](Source.md).

## A central cocharacter fixed by the twist

Write $\beta$ for the Levi automorphism and $\tau_y$ for the ambient
adjoint action at $j(y)$. The coordinate identities give
$\tau_y\circ i=i\circ\operatorname{Ad}(y)\circ\beta$ (`leviSquare`)
and an automorphism of $U$ compatible with $\tau_y$. At $y=1$ this shows
that $\tau_1$ preserves the range of $P$ on every test scheme. Indeed, the
multiplication isomorphism gives the two factors of each point on that same
test scheme, and the inverse automorphisms satisfy the inverse squares.

`LeviPerturbation.invariantCocharacter` gives a central cocharacter of $M$
fixed by $\beta$ whose composite with the inclusion presents $P$.
The proof starts with `parabolicDynamic` and the realization
of this parabolic by a central cocharacter of the given rational Levi in
[`OriginalLeviCocharacter`](../../GroupScheme/Rational/OriginalLeviCocharacter.md).
Call that cocharacter $\psi_0$. Each $\psi_n=\beta^n\circ\psi_0$ is central,
and the dynamic parabolic of $i\circ\psi_n$ remains $P$ by the preceding
stability and functoriality in both directions. Some positive power
$\beta^k$ is inner over the algebraic closure, so $\psi_k=\psi_0$ by
centrality and faithfulness of base change.

Choose a split component $a:A\to M$ and factor the $\psi_n$ through it as
$a\circ\nu_n$. The equality of the endpoints lifts to the lattice of $A$
by monicity. Thus $\psi=a\circ\sum_{n<k}\nu_n$ is fixed by $\beta$, as is
seen by shifting the sum by one term on points. To verify that the sum
still presents $P$, `sum_parabolic` uses the
[root-sign criterion for inclusion](../../GroupScheme/Rational/RootSignParabolicLie.md)
for $i\circ a$. On every relative root, either all the pairings are
nonnegative or all are strictly negative. The same alternative holds for
the sum since $k>0$. The rational Levi centralizer theorem now gives
$Z_G(\chi)=i(M)$ for $\chi=i\circ\psi$. Each $\tau_y$ fixes $\chi$.

## Excluding extra fixed points

`genericFixed` proves a scheme-theoretic containment for all but finitely
many $t\in\mathbb G_m(F)$. Work first over $\overline F$. Write
$\tau=\tau_y$. Finite geometric outer order of the ambient automorphism
implies $\tau^m=\operatorname{Int}(g)$ for some $m>0$ on geometric points.
`innerPower` obtains the conjugator by absorbing the successive inner
factors into the given inner power. In particular $g$ commutes with every
value of $\chi$. If $x$ is fixed by the action at $j(\psi(t)y)$, then
$\tau(x)=\operatorname{Int}(\chi(t^{-1}))(x)$. As $\tau$ fixes this
conjugator, iteration gives

$$
 g x g^{-1}=\chi(t^{-m})x\chi(t^{-m})^{-1}.
$$

Choose a closed linear embedding making $\chi$ diagonal with weights
$e_i$. The matrix $H$ of $g$ is block diagonal for the equal-weight blocks,
since distinct powers of a variable unit are distinct functions over this
infinite field. Let $X_d$ retain the entries of the matrix $X$ of $x$ with
$e_i-e_j=d$ and set all other entries to zero. Left and right multiplication
by block diagonal matrices commute with this projection. Hence

$$
 H X_d H^{-1}=t^{-md}X_d.
$$

If $d\ne 0$ and $X_d\ne 0$, then $t^{-md}$ is an eigenvalue of conjugation
by $H$ on the finite-dimensional matrix space. There are finitely many
weight differences and eigenvalues, and each nonzero power has finite
fibers on units. `genericBlock` therefore excludes every such nonzero
piece simultaneously outside a finite set. The map from rational parameters
to geometric units is injective, so pulling the exclusion back along this
map and inversion preserves cofiniteness.

The block condition is membership in the centralizer of the diagonal
cocharacter, and the embedding reflects membership in $Z_G(\chi)$. The
translated fixed subgroup has a closed affine model of finite type, smooth
by Cartier's theorem in characteristic zero. Thus
`range_le_of_algebraicClosurePoints` upgrades the containment of geometric
points in the closed Levi to containment of subgroup functors.

## Extending regular models

`ambientSemisimple` extends a stable Borel pair after base change to
$\overline F$. There $M$ still represents the dynamic centralizer and $U$
represents the dynamic unipotent subgroup, by base change and the radical
identification for reductive groups. A maximal torus of $M$ remains maximal
in $G$ by `IsMaximalTorus.comp_torusCentralizer`. For a Borel $B$ of $M$,
`borelExtension` applies the order isomorphism
`dynamicLeviParabolicCorrespondence`. Its image of $B$ is the subgroup
functor $BU$, minimal among parabolics inside $P$ because $B$ is minimal
parabolic over the algebraically closed field. A Borel of $G$ contained in
this image must therefore have the same range. The product description on
all test schemes shows that the extended Borel contains the chosen torus
and is preserved in both directions by the action. The two representations
of its range yield the required Borel automorphism. The torus automorphism
comes from the original stable pair.

Central translation leaves the Levi adjoint automorphism unchanged. Hence
the original regular model also works at $\psi(t)y$ in the Levi. Once the
ambient fixed subgroup lies in $i(M)$, the intertwining square and monicity
of $i$ identify it with the image of the Levi fixed subgroup on every test
scheme. `ambientRegular` uses the very same smooth affine model, composing
its inclusion with $i$. Its commutativity and toral identity component are
unchanged. This proves `genericRegular`.

## Preserving the test function and its vanishing integral

By local constancy and compactness of the topological support, all left
translations in some identity neighborhood preserve $f$ on its support.
Imposing the same condition on inverses gives equality everywhere
(`uniformTranslation`). For any homomorphism from an uncountable group to
a second countable topological group, the preimage of such a neighborhood
is infinite. Indeed, lift a countable dense sequence in the image. For any
parameter $t$, some lifted term $d$ has image close enough to the image of
$t$ that $d^{-1}t$ belongs to the preimage. Finiteness would make the
domain a countable union of finite sets. Here the domain identifies with
$F^\times$, uncountable by Baire's theorem. A countable field would have a
singleton with nonempty interior, impossible since the nontrivial valuation
takes arbitrarily small positive values. `goodParameter` consequently
supplies a parameter outside the finite exceptional set preserving $f$.

For $q=\psi(t)y$, every twisted conjugate of $q$ is the corresponding
conjugate of $y$ multiplied on the left by $\psi(t)$. The test values
coincide. Equality of the adjoint actions gives equal discriminants and
the same fixed subgroup functor. The source can choose different models at
the two points. The canonical isomorphism of their identity components
commutes with the inclusions, so the neutral rational subgroups are equal
(`neutralEq`). On this common quotient the weighted orbit functions agree,
including the branch where the character is nontrivial on the subgroup and
both functions are zero.

Uniqueness of Haar measure on the closed subgroup and
[`IsCompatible.smul_eq_smul`](../../Analysis/Local/QuotientCompatibleScaling.md)
express the quotient measure at $y$ as a scalar multiple of the one at $q$,
since both use the same ambient Haar measure on $M(F)$. Thus vanishing of
the integral at $q$ implies vanishing at $y$. If the common discriminant
factor is zero, the normalized value at $y$ vanishes directly. Applying this
argument to each regular Levi point proves the asserted kernel membership.
