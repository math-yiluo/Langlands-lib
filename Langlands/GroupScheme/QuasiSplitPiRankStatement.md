# Quasi-splitness and split rank of finite products

`Langlands.GroupScheme.QuasiSplitPiRankStatement` concerns a family
$(C_t)_{t\in I}$ of quasi-split groups over a field, indexed by a finite
type with a `Fintype` structure. In the sense of `IsQuasiSplit`, each
factor is connected reductive and has a geometric Borel subgroup defined
over the field. The assertion is that `pi C` is quasi-split and

$$
  \operatorname{splitRank}\Bigl(\prod_{t\in I} C_t\Bigr)
  = \sum_{t\in I}\operatorname{splitRank}(C_t).
$$

The sum takes values in the extended natural numbers. The empty family
is included, giving the trivial group and rank zero.

This formulation combines the binary product property `IsQuasiSplit.tensor`
with the rank calculation suggested by projecting split tori to the two
factors and taking products of maximal split tori. It applies in particular
when forming a quasi-split product of restrictions of scalars in the
comparison of simply connected groups in `KottwitzKillingCoversStatement`.
