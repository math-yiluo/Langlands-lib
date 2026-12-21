# The distribution identity from twisted unit orbital integrals

`UnitExtensionStatement` states a conditional form of the passage in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.4–8, pp. 303–309. Suppose the scalar sums agree on the ambient
strongly regular rows of every member of the family `p`. For a member
with `InducedClasses` and `UnitShifts`, the assertion is that every stable
distribution $\delta$ with finite orbital support has transfer ${}^tT\delta$
with finite orbital support and
$$
   r^{\mathcal E}(\delta) = r({}^tT\delta).
$$
Here $T$ is the same test transfer as on the regular rows. The left side
uses `distributionTower` and the coefficients of the induced elliptic
data at the root. The right side is the ordinary form of this member.
The Haar coordinates on both sides are those of `InducedRegular`, with
compact level of volume one. The conventions on distributions come from
I.2.4, pp. 34–35, I.5.1, pp. 119–120 and I.5.4, pp. 129–130.

## Equisingular classes

`LeviSlices.UnitData` requires local properness of the incidence of
conjugators meeting the unit modulo the Levi and compatible measures
with the stated countability, separation, local compactness and
finiteness conditions. A transverse determinant is continuous and
nonzero at the given class. Nearby, the relative factor is the square
root of its normalized absolute value and `PointFormulas` holds. In
particular the integrals defining relevant orbital generators converge,
the Levi integral descends to the test quotient and the ambient formula
uses the same centralizing subgroup and Haar measure.

These conditions are imposed above every equisingular stable class, on
the ordinary side and on all central translates of the auxiliary lifts.
The same `AuxiliaryRows` give the lift on the geometric dual and the
class maps for the translated slices. With unitary characters,
`GeneratorCoverageStatement` supplies the generation in `OrbitData`.
The integration in stages of `OrbitAtClassStatement` and the local lift
in `AuxiliaryTransportStatement` then give the inputs to
`ClassGermStatement`. This is the local expansion step of II.2.1–3,
pp. 259–263 and II.4.5, pp. 304–305.

## Moving classes

`UnitShifts` uses the central parameters, character restriction, diagrams,
point translations, class action and geometric centralizers of
`InducedShifts`. Translation uses the full Levi matching. The action on
stable classes tends to the original class as the parameter tends to one.
The field is nonarchimedean local of characteristic zero with residue
characteristic $p>5$. Each member carries `ExponentialBound`. The number
of basis characters in `RestrictedCharacters` is bounded by its dimension
parameter. Thus `RestrictedCharacterStatement` and
`PairedSeparationStatement` apply to the two character sets, including
the doubled exponents in restriction.

`UnitDescent` requires a weighted Levi diagram with top form the given
ordinary form, a flat family, and `UnitOrbits` for the translations. The
character is unitary and `HasValues` places the normalized relevant orbital
integrals among the generators. The orbit hypotheses include the charts,
integrability and prescriptions for the unshifted values by deformation
in `DeformationGerms`, following II.1.5, pp. 194–196 and II.1.7,
pp. 199–203. The integral analysis uses Arthur, *The local behaviour of
weighted orbital integrals*, §6, pp. 250–254. `AuxiliaryRows.UnitMotion`
requires the same data on each auxiliary ordinary space, with lifted
translations matching locally on regular rows and commuting locally on
tests with each fixed central translation.

The two conclusions needed from each `UnitDescent` are the ordinary
realization of the translated germ and coverage of finite orbital support.
They follow from `DeformationGermsStatement` and `GeneratorCoverageStatement`
respectively. Applying `AuxiliaryShiftStatement` also gives the translated
auxiliary terms. These are precisely the inputs to `InducedIdentityStatement`
together with the equisingular expansion and pointwise transport data.

This module gives the statement without proof. It presupposes the scalar
identity and the indicated presentations, matching, geometric shift and
integral hypotheses. It does not construct them for every unramified datum
of II.4.1, p. 300, or address nonstandard transfer.
