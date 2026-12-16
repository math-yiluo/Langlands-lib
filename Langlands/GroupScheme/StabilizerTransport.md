# Stabilizer fibres and conjugation

Let a group scheme `G` over `S` act on an `S`-scheme `Z` by `b`. For a
`T`-point `x` of `Z`, `ActionStabilizer.fibreGroup b x` is the pullback
along `x` of the group scheme `stabilizerGroup b` over `Z`. The map
`fibreInclusion b x` uses the pullback comparison to land in `G` over `T`.

`ActionStabilizer.FibreTransportStatement` assumes `Z` separated over `S`.
It asserts that the universal stabilizer embeds as a closed subgroup of
`G` over `Z` and that each `fibreInclusion` is a closed subgroup. For
every scheme `U` over `T`, the image on `U`-points consists of precisely
the elements of `G(U)` fixing the restriction of `x` to `U`.

For `g ∈ G(T)` carrying `x` to `y`, the statement also gives a unique
isomorphism `e` of group schemes over `T` from the stabilizer of `x` to
that of `y` satisfying `IsTransport b x y g e`. This condition says that
`e` followed by inclusion equals inclusion followed by conjugation by `g`.
If the source stabilizer is a commutative group scheme, the same `e`
works for every such `g`.

The source of this formulation is Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §2.1, printed pp. 29–30,
particularly the definition of `I` and the descent argument in the proof
of Lemma 2.1.1 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The generalization to arbitrary actions on separated schemes comes from
the closed diagonal and the group law. The difference of two transporters
belongs to the source stabilizer, where it acts by an inner automorphism.
This statement isolates the transport needed for the adjoint action.
It does not assert commutativity of regular centralizers or effective descent.
