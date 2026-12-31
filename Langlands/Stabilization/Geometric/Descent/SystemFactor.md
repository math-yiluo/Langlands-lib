# Descendant factors for simultaneous classes in one coefficient system

This derives the representative comparison needed to use the raw unipotent
coefficient of a descendant in Arthur's *A stable trace formula I. General
expansions* (`arthur-stable-trace-formula-I`). The orbital ratio occurs
in (1.4), p. 19, raw pair descent in (2.4), pp. 27–28, and the sum modulo
central units in (2.6), p. 30. The comparison is for the regrouping in
*A stable trace formula II. Global descent* (`arthur-stable-trace-formula-II`),
(1.4), pp. 12–13, and (2.8), p. 25, which uses the full rational component
order in the quotient.

`SystemCover` is the bounded-lift hypothesis of `SystemData`. Over every
rational semisimple class admitting a bounded representative it supplies
one such representative, a measured descendant and the ordinary pair
formula in the given coefficient system. A `ClassLift` additionally
specifies a Jordan pair on the chosen semisimple representative in the
required simultaneous class, meeting the outside levels.

For a label in the given semisimple block, `SystemCover.lift` constructs
a `ClassLift` whenever the source weight is nonzero. Indeed a representative
of the class already provides a bounded semisimple lift by the weight test.
After applying the cover, `RationalPair.normalize` puts the pair on the
new lift. Conversely every `ClassLift` forces nonzero weight. Its entire
fibre of simultaneous classes over the same semisimple quotient class is
finite by the local unipotent finiteness of the descendant.

`ClassLift.Factor` uses the descendant raw function of the given system
in `MeasuredOrbit.FactorAt`. At an admissible label `ClassLift.row`
constructs an ambient orbit using the normalized germ data. Equality of
simultaneous classes identifies its label. The ordinary pair formula then
yields a measured representative, a factor and the source identity in the
original bases.

Assume unipotent raw projection and compatibility of the ambient raw
products under changes of representative and measure. `ClassLift.factor_eq`
uses uniqueness on the fixed descendant to extend the source identity to
every measured representative of the class. `ClassLift.unique` compares
two lifts using a single such representative and cancels the nonzero
weight and inverse component order. The two descendants may differ.
