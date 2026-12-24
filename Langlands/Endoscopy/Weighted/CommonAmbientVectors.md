# Common representatives in the ambient pinned group

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, compares representatives on the covering Levi with the
ordinary representatives after adding a central Lie element. Here the
two inclusions into the ambient groups are composites of the inclusions
of the smaller and larger standard faces of a matching construction.
All statements use the same common refinement.

* `ambient_center` proves that the ordinary inclusion sends the shift to
  the central component of the matching parameter. After extending the
  field, each side is a specified central toral vector. The map of the
  smaller face sends the central cocharacters to the corresponding ones
  in the larger Levi. The map of the larger face cancels the identification
  of its cocharacters with those of the ambient group. Injectivity of
  extension gives the equality over the original field.
* `ambient_class` lifts an ordinary representative through the shifted
  bijection. Uniqueness of the transported shift allows the use of the
  commuting square in `IdentifiesClasses`. The inner Levi shift theorem
  then puts the vector in a toral class. Its conjugator maps to the
  ambient group, where the cocharacter comparison gives the original
  regular toral parameter.
* `ambientCoverPoint` uses the barred coordinates in the cocharacter
  lattice of the ambient cover. `ambientCoverPoint_regular` checks each
  root by the root comparison for the covering and the vanishing of roots
  on the central summand. `ambient_cover_class` maps the refined representatives
  into the inner Levi class, uses its toral coordinates, and pushes the
  conjugator and coordinates through the upper face.

These are comparisons in the pinned groups. Transport to the centralizer
of an individual twist also needs an alignment of the ambient groups.
