# Transport of level Hecke algebras

Let `e : G ≃* H` be a group equivalence carrying a subgroup `K` onto a subgroup `L`.
Over a commutative ring `R`, `levelHeckeCongr` identifies the level Hecke algebras of
`K` and `L`. The coefficient at `e(g)L` of a transported element equals its original
coefficient at `gK`.

The equivalence of coset spaces commutes with the translation actions of the
identified groups. Reindexing finitely supported functions therefore restricts to
an equivalence of the invariant spaces. In the action of a Hecke element on a
fixed vector, reindexing the coset sum preserves its value. Applying this
identity to the permutation representation proves preservation of convolution.
The identity cosets correspond, so their delta functions correspond as well.

The statement and proof use the coset model of
[`LevelHeckeAlgebra`](../../Shimura/LevelHeckeAlgebra.md).
