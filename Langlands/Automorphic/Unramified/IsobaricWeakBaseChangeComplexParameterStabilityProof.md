# Galois stability of the complex parameters of an isobaric weak base change

`isobaricWeakBaseChangeComplexParameterStability` proves
`IsobaricWeakBaseChangeComplexParameterStabilityStatement.{uF, uE, uV, uW}`.
For isobaric data `DE` weakly lifted from `DF`, any two attached complex
parameter lists above `v` agree up to permutation in the chosen coordinate of
`v`. [Target statement](IsobaricWeakBaseChangeComplexParameterStabilityStatement.md)

Choose `τ` with `w' = τ⁻¹ • w` using `galoisPlacesAboveEquiv`.
`isobaricWeakBaseChangeEquivariance`, applied to the identity on the base
field and `τ` upstairs, shows that `DE.galoisConj τ` is another weak base
change of `DF`. The Euler constituent recovery conjunct of
`cuspidalSpectralRigidity` for the upper field lets
`IsWeakBaseChangeOf.unique_of_eulerConstituentRecovery` identify these
two multisets of cuspidal classes. The rigidity proof uses absolute
convergence and the pole profile of cuspidal pair L-functions.
[Equivariance](IsobaricWeakBaseChangeEquivarianceProof.md) ·
[Rigidity](CuspidalSpectralRigidityProof.md) ·
[Weak base change uniqueness](IsobaricWeakBaseChangeUniquenessProof.md)

Conjugate each entry of the constituent enumeration for the parameter at
`w'`. On a representative of that entry,
`hasComplexPlaceParameter_galoisConj` transports the corresponding block
from `w'` to `v` and then to `w`. Each transport is the identity or a
characterwise conjugation, and so preserves list permutations and commutes
with flattening. The resulting aggregate is a parameter of `DE` at `w`
by the equality of constituent multisets.
[Transport of constituents](CyclicWeakBaseChangeComplexPlaceComparisons.md)

For uniqueness at `w`, the proof assigns each class the multiset of a
chosen attached parameter list when one exists. The assignment agrees with
every attached list by `PositiveRankCuspidalClass.complexPlaceParameters_perm`.
An aggregate parameter multiset is the `Multiset.bind` of the constituent
multiset with this assignment. Indeed, `Multiset.bind_map` reduces the bind
to the constituent enumeration, and `Multiset.coe_join` identifies the
result with the flattened list of blocks. Every constituent used in the
bind has an attached list from the enumeration. Thus the comparison keeps
all multiplicities and applies also when both places are `w` or the
constituent multiset is empty.
[Cuspidal parameter uniqueness](../CuspidalComplexPlaceParameterUniqueness.md)

The two lists at `w` are therefore permutations of each other. Applying
transport from `w` to `v` to both lists cancels the last transport on the
list from `w'` by `complexPlaceParameterTransport_involutive`.
[Transport involution](ComplexPlaceParameterTransportInvolution.md)

This proof combines the Library's arithmetic equivariance, constituent
recovery and local parameter results. The global arguments have classical
counterparts in Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter III, Theorem 4.2(c) on uniqueness
of weak lifting for data induced from unitary cuspidal representations in
prime cyclic degree (printed p. 202, PDF p. 216), and Proposition 4.4(iii)
on compatibility of lifting with conjugation (printed p. 210, PDF p. 224).
Registered source `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
