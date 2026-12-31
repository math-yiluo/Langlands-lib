# Unit tests for toral data on twisted Levi spaces

The field `ToralFrame.P` is a geometric datum with the [torus correspondence](../../TransferFactor/ToralRelativeStatements.md). Both `ToralUnits` and `ToralComparisonStatement` use these frames, including their separate unramified and reference conditions.

Lemaire–Mœglin–Waldspurger §§2.1, 2.6–2.9 specify the relevance condition,
the unramified toral data and the two convolutions. In particular §2.8,
Theorem 1 concerns the unit. The right convolution of Theorem 2 uses
$\omega^{-1} f$. `ToralComparisonStatement` isolates the unit tests of these
formulas in rational coordinates over a nonarchimedean local field of
characteristic zero. It is a comparison of predicates.

## Realizations and scope

Fix `UnramifiedSource U`. A `ToralFrame U` contains a `RelevantLevi U W`
with rational point $x$ in the ambient level, translated inclusion $m\mapsto
 i(m)x$, restricted character, intersection level and fixed-center condition.
This includes the choice of the full group with $x=1$. The Levi source has
its own `UnramifiedSource W`. Both target groups are commutative, split as
tori over the maximal unramified field, and use the identity twist. The
auxiliary level projects onto the specified integral target subgroup.
The frame requires compatible measures, ellipticity, a commutative endoscopic
dual group, the inertia tests `UnramifiedParameters`, and the two characters
obtained in the prime convention. It supplies root data along the orbits,
relative agreement and the value $\Delta_{II}$ at a `Reference` pair as in
Mœglin–Waldspurger I.6.2–3.

`ToralUnits U family` asks for `Spherical.UnitMatches` at **each** member of
the given set of realizations. To express the full premise one must take
realizations for every relevant Levi, including the ambient group, and every
elliptic unramified toral datum, with the actual geometric factors. The set is
an explicit parameter. There is no assertion of coverage, existence of a
reference pair, or correctness of arbitrary splitting classes and cycles
supplied to `GeometricDatum.Terms`. This comparison neither deduces the unit
lemma from the frame conditions nor extends the unit test to all Hecke tests.

## The comparison

The equivalent `unitActions` tests use `PairMatches` at the two units with
the indicated right action. On $cz$, with $z$ in the auxiliary level, the
right unit has value $\chi(c)^{-1}$. Trivial central image gives the ordinary
indicator. In `unitSums` the source sum uses `rawFactor`, hence retains the
twist determinant and discriminant quotient. The target is the value at the
row times the quotient mass. This follows from commutativity over the
algebraic closure and triviality of conjugation through lifts. No probability
normalization on the orbit measure is imposed. The statement also transfers
the Waldspurger group bound and the ambient unit to the Levi, gives the
stable integral of any test, and detects when the unit integral is nonzero.
Consequently a matching row with empty source locus lies outside the product
of the central image and the level.
