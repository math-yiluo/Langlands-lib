# The class bijection on covering Lie algebras

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 153–154, (3)–(6), considers rational points of stable classes on the two covering Lie algebras. In (4) the acting groups are the ordinary rational Levis. In (5)–(6) the smaller covering group acts on the same smaller class.

For a covering Levi with central shift $S$, `Shift.Points` is the rational locus of the geometric orbit of the lifted base vector. `Shift.Classes` is a quotient of this locus. Its equivalence relation is pulled back through $S$ from the ordinary Levi action. `action_iff` identifies it with conjugacy under the ordinary rational Levi acting directly on the covering Lie algebra, since the shift is injective and equivariant. `labels` labels these classes by any system of ordinary representatives in the shifted orbit. The shift is a bijection of the two stable loci, so lifting the representatives gives both injectivity and surjectivity.

`Outer.includePoint` maps a rational covering Lie point by the differential of the inclusion inside one ambient cover. A geometric conjugator maps to a geometric conjugator. For the two Levis in a rational frame the smaller ordinary representatives also represent the larger stable orbit by the ordinary Levi class theorem. `Refinement.inclusionEquiv` uses this common indexing to obtain (4). `inclusionEquiv_apply` checks the value on every point by differentiating the square and mapping the rational conjugator through the lower inclusion. Thus this is the map of (4) itself.

Finally `labels_point` sends each refined point back to its original ordinary class using its inverse transporter. It applies to the finite family of representatives of the covering group from `Refinement.refined`.
