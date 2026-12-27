# Agreement of the levels outside finitely many places

The unit in the change of places of J. Arthur, *A stable trace formula I.
General expansions*, §2, pp. 30–34, uses the compact subgroups at the
new places. This module compares the levels used by the raw families
with those from the restricted product in `GlobalKGroup`.

`LevelProduct` says that every tuple in the product of the chosen
subgroups comes from an adelic point of the component. The restricted
product characterization `restricted_integralLevels` implies this if
the chosen subgroups are contained in the distinguished integral ones
at almost every place. Conversely, at every failure of containment
choose a point witnessing that failure, and choose the identity at
every other place. The resulting single tuple is adelic by hypothesis,
so it is integral outside a finite set. This proves `levelProduct_iff`.

The raw source already supplies the reverse containment almost
everywhere. Thus `agreement_iff` identifies the product hypothesis with
agreement almost everywhere, simultaneously on the finitely many
components. In particular the distinguished levels themselves satisfy
the product condition. `product_of_hyperspecial` gives a further
sufficient condition. If the distinguished levels are hyperspecial
outside a finite set, their maximal compactness forces equality
where the containment holds and the chosen levels are hyperspecial.

`almost_integral_levis` restricts to the finite places and intersects
the resulting cofinite sets for the ambient group and its finitely
many proper Levis. The equality of the original place sets for Levi
induction is used here. This controls the exceptions for the integral
subgroups. Transfer and other conditions on new places require their
own control.
