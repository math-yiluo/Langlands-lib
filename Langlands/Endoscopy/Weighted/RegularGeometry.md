# Geometric cases at a regular group argument

Fix an induced datum `P`, a regular generator `j` and a rank bound `N`.
`RegularGeometry` records a choice of geometric data at this generator.
The distinction between the main transfer and the auxiliary transfers
comes from Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.4.2–4, pp. 301–304. The compact case organizes the
descent in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, pp. 154–155 and §§6.1–3, pp. 158–173. The three constructors are
internal sufficient conditions. This module does not assert that they
exhaust all unramified data.

* `excluded` checks that every class in the main transfer misses the
  hyperspecial coset under all rational conjugations. At each auxiliary
  node, each nonzero term of every centrally translated row must have
  a unit evaluation on a class missing its coset.
* `ramified` supplies a ramified cover for the main transfer. Each
  auxiliary node can either miss the unit as above or have its own
  ramified cover.
* `compact` supplies a `CompactCover`. A common `CompactRegular` relates
  the main argument and the nodes used in stable subtraction. There is
  a cover with barred charts for the main transfer and an auxiliary cover
  with barred charts for each node. The `LocalModels` at all these
  arguments use the same bound `N` for the relevant original and barred
  ranks.

`StandardSource` and `PairedSource` ask separately for the two families
of local Lie equations in the compact case. They impose no conditions in
the first two cases. The form of these equations follows Halleck-Dubé,
*The weighted fundamental lemma for non-split groups*, Theorems 16.6
and 17.9, pp. 152 and 174.

`RegularGeometry.cases_of_models` derives the corresponding disjunction
in `RegularDescentStatement`. In the first case `offUnit` passes from
individual summands to the translated row. In the second case the cover
cancellation theorem applies to each ramified argument. In the compact
case `CompactCover.descends` derives the grouped expansions from the
charts and the auxiliary central translations. These steps use toral
orbit closedness, cover reduction and the comparison of torus measures
as hypotheses. `CompactCover.lie` specializes the two sources at the
main argument and every node, using weighted facet independence,
`2 < p` and `WaldspurgerGood N p` for the residue characteristic `p`.
