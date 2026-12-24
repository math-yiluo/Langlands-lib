# Keeping the ambient centralizer local to one twist

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, fixes a surviving twist after (2), applies descent to its
classes in (5), and compares the resulting rows with barred rows after
(6). The ambient connected centralizer, its faces and the orbit measures
can therefore vary with the twist.

`SurvivingClasses.classContribution` collects the terms with a given original
group label at one twist, including the component index. `average_classContribution`
splits the finite sum in `SurvivingClasses.fibre` by twist. The averaging
denominator is the number of surviving twists.

`ClassDescent.IntegralAt` and `FactorAt` require the two expansions
only on the chosen twist. `refined_at` clears the component order,
distributes the factor across the integral sum and applies the factor
expansion. `contribution_eq` regroups by face and passes from pairs of
ordinary classes and refined orbits to Lie classes using the face
bijection. `toLabel` remembers the original group class throughout.

`LieDescentRow.Fibres` expresses the resulting sum for each group label.
There are two ways to combine twists.

* When the multiplier is one, `fibres` applies to the original rows.
  `Fibres.reindex` transports these identities along face equivalences
  and `LieDescentRow.Identification`, which gives equality of individual
  terms. `groups_of_fibres` then averages the labels on the common rows.
* `scaled_fibres` includes the twist multiplier and inverse number of
  twists in each row scalar. `groups_sigma` sums over the disjoint union
  of the face sets, so the rows can vary freely with the twist. The
  resulting grouping has averaging denominator one.
