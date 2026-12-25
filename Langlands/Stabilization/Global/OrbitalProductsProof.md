# Passing from restricted orbital formulas to localization

`orbitalProducts` proves `OrbitalProductsStatement` for the assembly of
local tests used in Arthur, *The Endoscopic Classification of
Representations*, §3.5, p. 161, before (3.5.9).

Fix a regular index. `GroupsRows.product` reindexes the selected orbital
product by `JointTensorStatement`. The infinite product equals the joint
evaluation by `GroupsRows.infinite`. For the finite product, attach the
membership proofs to the selected finite places and use `GroupsRows.place`
and the equality of `finiteFactors` with the inputs on those places.

The source tensor has the required outside level by preservation under
the twist. Thus `InactiveAt` applies to the original transfer. For each
active coordinate use its `Refines` equalities and the unit fundamental
lemma to identify source and stable units off the finite set.

For the transfer formula, choose the joint test from `JointTensorStatement`.
The source test equals the restricted product with that test and the given
finite factors, after identifying the level subgroups. Apply the restricted
source formula. Equality of the two functions of outside places transports
its `HasProd` with the same value, including when the value is zero.
Replace the weight by the matching weight and combine the joint and finite
evaluations with `GroupsRows.product`. Apply the same argument to the
stable formula using the target subgroups and target unit equality.

Finally, for a Hecke system, regard each test satisfying the level condition
as a member of the corresponding level submodule. Every datum outside the
chosen superset is outside the active set, so `Admissible.inactive` gives
zero on this test. The orbital map of `family` is the one in that formula.
