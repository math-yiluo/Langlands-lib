# Eventual admissibility of symmetric Hecke tests

`AllowedLevelsStatement` connects two descriptions of the tests used to compare the discrete spectrum. Arthur, Theorem 1.5.2 and (1.5.3)–(1.5.5), pp. 45–46, and Mok, Theorem 2.5.2 and (2.5.1)–(2.5.8), pp. 34–35, motivate working on the symmetric Hecke module. The assertion here is an internal change of test space for the ordinary action with trivial central subgroup.

Assume `PlaceTestsStatement`, `FiniteSlicesStatement`, `StandardModel.FinitePlaceProductStatement`, `HeckeLevelsStatement` and `RestrictedHeckeStatement`. Fix a Hecke stage with `HeckeDiscrete` data, symmetries and outside subgroups covering compact sets in the sense of `HeckeData.Covers`. For each symmetric test there is a finite set of finite places such that at every larger set the test is at that level and belongs to the span in `AllowedTest`. The same set works for every smooth presentation of the group of the indicated relative dimension.

The span uses integrable tensors with a joint smooth compactly supported infinite factor, Schwartz–Bruhat factors at the indicated finite places and unscaled subgroup indicators elsewhere. The level and symmetry conditions apply to the resulting function. No factorization of that function as a single tensor is required.
