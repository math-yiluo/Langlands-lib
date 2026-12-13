# Arithmetic Frobenius in a finite unramified completion

`unramifiedCompletionFrobeniusEmbedding` proves
`UnramifiedCompletionFrobeniusEmbeddingStatement`. For an unramified prime
`q` above `p` in a finite Galois extension `L/K`, it gives an embedding of
`L_q` over `K_p` into the fraction field of the completed maximal unramified
integers. The image is the fixed field of the power of arithmetic Frobenius
with exponent `[L_q : K_p]`. Frobenius on this image restricts to the arithmetic
Frobenius at `q` on the copy of `L`.

The proof identifies the normalized local-field valuations with the standard
adic completion valuations. The completion map preserves these valuations
because the ramification index is one. The construction in
`FrobeniusLinearEmbedding` then supplies the embedding and a generator `c` of
the local Galois group. Its order is the local degree, and `fieldMap_algebraMap`
identifies the map on the base field.

The integer map of the embedding induces an injective map of residue fields.
If an integer maps to a unit, its inverse belongs to the source integer ring by
`FrobeniusFieldEmbedding.mem_integers_iff`. Under the residue map the action of
`c` is the power by the base residue cardinality, as follows from
`residue_arithmeticFrobenius`. Normality of `L/K` restricts `c` to `L`.

The comparison in `Langlands.ClassFieldTheory.Global.Artin.CompletionResidueComparison`
identifies the quotient by each prime with the canonical residue field of
its completion. At `p`, `completionResidueEquiv` identifies the cardinalities
that determine the exponent. At `q`, `completionResidueEquiv_mk` and
`globalIntegerMap_coe` transfer the power formula to the quotient of `𝓞 L`
by `q` using the embedding of `L` into `L_q`. Uniqueness of arithmetic
Frobenius at an unramified prime identifies the restriction with `arithFrobAt`.
