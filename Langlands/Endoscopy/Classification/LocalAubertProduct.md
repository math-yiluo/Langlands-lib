# Product presentations for the support rank

In the sign calculation of AGIKMS §5.4, a parabolic induction or a
Jacquet module relates a larger classical group to a product with a
smaller classical group. The purpose of `LeviProduct` is to use the
cuspidal presentations on the two factors in the rank comparison of
`LocalAubertSupport`.

Let `D` be a rational chart, `K` a subset of its simple roots and `J`
a subset of `K`. Put `I₀ = leviIndex K J`. `LeviProduct` gives an
isomorphism of topological groups from the standard Levi at `K` to
`G × H`. It requires that the parabolic, Levi and unipotent subgroups
cut out inside `K` at `I₀` correspond to the products of the specified
subgroups of `G` and `H`. The object `datum A B` transports the external
tensor of the two inducing representations back to the standard Levi
at `I₀`.

## Induction and subquotients

* `external_subquotient` tensors two subquotient presentations. Over the
  complex numbers tensoring preserves the injections into the ambient
  objects and the surjections onto their subquotients.
* `datum_irreducible` applies Schur's lemma on the admissible first
  factor and irreducibility of the external tensor, then transports the
  result through the subgroup equivalences.
* `inducedIso` uses `Plancherel.normalizedProductInductionTensorEquiv`
  for the tensor of the two normalized inductions. This comparison
  accounts for the product of the normalizing characters. Transport
  through the three subgroup comparisons and cancellation of the
  subgroup equivalence give the inner normalized induction at `I₀`.
  Both factor groups here are second countable, locally compact and
  nonarchimedean, and the two parabolic quotients are compact.
* `series` combines the subquotient and induction comparisons with
  irreducibility and cuspidality of the transported datum to give the
  required `LeviSeries` presentation.

## Rank comparison

`product_rank_drop` specializes the second factor to the points of a
rational chart `E` with a specified support series at `I` for the
residual packet representative. Compactness of the second quotient
follows from the standard parabolic quotient theorem. For the first
factor one supplies an irreducible admissible inducing representation
`A` and a subquotient `X` of its induction. One also supplies cuspidality
of the smaller product datum for irreducible cuspidal second factors at
`I` and a `LeviRestriction` from the supporting Levi at `I₀` to the one
at `I` with kernel basis of size `n`.

The ambient representative can occur in induction from the product of
`X` and the residual representative, or that product can occur in its
Jacquet module with `X` nonzero. In the latter case a nonzero pure
tensor supplies nonzeroness and the subquotient is transported back
from product coordinates. The two rank transfer theorems then yield
the same ambient support rank. Split restriction identifies it with
`n` plus the residual support rank. The subgroup comparisons,
cuspidality and the geometric restriction are hypotheses for this
application.
