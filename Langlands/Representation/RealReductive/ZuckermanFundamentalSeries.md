# Reduction to a family of lowest Verma cohomology modules

The internal predicate `Zuckerman.IsFundamentalSeriesFamily` asks that for a fixed positive system, defining element, relative subalgebra and degree, the cohomology modules for all regular parameters in the chamber satisfying the integrality and lowest compact weight hypotheses be irreducible, admissible, unitarizable and have the prescribed Blattner spectrum. Here `GKModule.IsIrreducibleAdmissibleUnitary` groups the first three conditions, with unitarity expressed by existence of an invariant positive form skew for the real Lie action.

`Zuckerman.fundamentalSeries_of_family` **assumes** such choices exist for every compact Cartan and positive system under the group hypotheses. It deduces `CompactCartanFundamentalSeriesStatement` as follows.

* For the original parameter, take the indicated cohomology module. Its scalar central character follows from `lowestVermaModule_central`.
* A dominant shift preserves strict dominance and hence regularity and the chamber. The integrality condition is additive. The lowest compact weight increases by the same shift, preserving dominance on compact positive roots and analytic integrality.
* Apply the family hypothesis at the shifted parameter, in the same degree. `exists_translation_lowestVermaGKModule` gives an equivalence of the required translation with this module. Under the equivalence stable subspaces map to stable subspaces, compact admissibility pulls back along an injective compact intertwiner, and pulling back the positive invariant form preserves infinitesimal skewness.

The existence of the cohomology families is a separate mathematical input to this reduction.
