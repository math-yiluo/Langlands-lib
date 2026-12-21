# The two Lie inputs at a compact argument

`CompactLieData.LocalModels.specialize` derives the all-regular Lie
hypotheses for one compact descent from local equations over the Laurent
series field of the residue field. These inputs follow the form of
Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
Theorems 16.6 and 17.9, pp. 152 and 174. The indexing by barred Levis
and by common parameters comes from Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§6.1–3, pp. 158–173.

## Local equations

`StandardSource` requires `BarredLieRow.LocalModel.Source` at each
face with nonzero determinant. Its integral parameter equation uses the
ordinary character, the prescribed induced diagrams and the two centre
indices. The model and comparison hypotheses of `BarredLocal` identify
the resulting equation on the entire regular locus with that of the
barred row.

`PairModel` specifies both unramified stable Lie families at a common
index and the invariant metric on the first side. The second frame uses
the real push along the isogeny. It asks for geometric inputs for both
induced diagrams over the comparison field, paired measures on integral
parameters, and presentations by ordinary class sums of the two local
stable evaluations. `PairedSource` requires `PairedLocalIdentity` on
those diagrams. At corresponding integral parameters the first stable
value equals the nonstandard coefficient times the second, with compatible
centralizer measures. `PairModel.laurent` combines this hypothesis and
the geometric data into `LaurentAt`, specializing the prime to the
residue characteristic. `LaurentAt.regular_of_rank` gives the comparison
for all regular parameters of the induced pair.

## Range

Both source identities are hypotheses. So is weighted facet independence
for the field comparisons. The same bound `N` must control the character
ranks of the original and barred data. The standard step uses the
surjective placement on each face. The nonstandard step uses `pair_ranks`
for both members of every pair. There is no bound on the number of
common parameters in this argument.

The residue characteristic must exceed two, satisfy `WaldspurgerGood N`,
be prime to the order of the splitting quotient and pass the lattice
compatibility test for each induced isogeny. The last two conditions
are fields of `LocalModels`. These tests are separate from the group
exponential bound. The parameter `p` of the compact projection data is
unused in this step. The group application takes it to be the residue
characteristic.
