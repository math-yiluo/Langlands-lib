# Empty support in ramified descent

Waldspurger, *Le lemme fondamental pondéré tordu*, §5.4(i), pp. 152–153,
first disposes of an empty diagram locus and then restricts the class
sum to the classes surviving the hyperspecial support test. Section 6.1,
p. 158, applies vanishing also to the groups entering stable subtraction.
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.2–3, pp. 301–303, use integration over an auxiliary center.
`RamifiedSupport` separates these support tests by group.

`RamifiedTransfer` requires a ramified cover presentation whenever there
is a matching index with some conjugate meeting the unit. With a cover,
`cancellation` uses its change of variables for each face. Without such
a cover, each representative has a diagram, hence each misses the unit
under all conjugations. Its ordinary evaluation vanishes by the support
lemma. The resulting zero summands are grouped using the empty family
of Lie rows, with averaging denominator one. This construction also
applies when there are no representatives.

`AuxiliaryArgument.Ramified` asks for a constant height on the unit
and an integral kernel on the center. At a translate of the required
height it identifies the row, including the central character, with an
ordinary transfer satisfying `RamifiedTransfer`. That translate gives
a single central coset resolving the average, and `center_of_transfer`
carries the ordinary grouping to the central average. If no translate
has the required height, `height_mem` rules out every nonzero integrand
value. The empty set of cosets then resolves the average and the empty
family gives the grouping.

`RamifiedSupport.cancelled` yields `InducedRegular.Cancelled`. Each
auxiliary node can also use the direct orbit support test `Misses`.
The main and auxiliary decisions need not agree. The hypotheses retain
the cover calculations for contributing classes, the coefficient
identifications, and the orbit and measure results used by cancellation.
The module does not infer those data from ramification alone.
