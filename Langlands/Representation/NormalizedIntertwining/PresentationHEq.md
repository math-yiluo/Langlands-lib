# Restricted normalized presentations along equal data

Module `Langlands.Representation.NormalizedIntertwining.PresentationHEq`.

Restricted normalized presentations of `N(σ, π, ·)` transport along an equality of block shapes
with heterogeneously equal (`HEq`) blocks, permutations and parameter maps. The transport keeps
the denominators and the numerators (up to `HEq`). All proofs are by `subst` of the equalities.

## Declarations

- `exists_restrictedPresentation_heq`: a restricted normalized presentation for equal data.
- `RationalFamily.heq_num`: heterogeneously equal families have equal denominators and
  heterogeneously equal numerators on heterogeneously equal arguments.
- `RationalFamily.exists_heq_target`: a rational family transports to equal target data.
- `cleared_comp_heq`: a cleared composition identity transports along equal intermediate and
  target data.
- `range_num_heq`, `range_value_heq`: statements about ranges of numerators and of values
  transport along equal target and source data of the embeddings.
