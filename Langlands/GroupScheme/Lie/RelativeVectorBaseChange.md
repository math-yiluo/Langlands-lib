# Canonical comparisons for relative Lie schemes

`RelativeVectorBaseChangeStatement` specifies four properties of the
identity-kernel models in `Langlands.GroupScheme.Lie.RelativeVector`.
It works over arbitrary schemes and assumes a model of the initial group.

1. Given an isomorphism `i` of group schemes over a fixed base and models
   `V`, `W` for the two groups, there is a unique isomorphism `V.X ≅ W.X`
   satisfying `IsRelativeVectorIso`. On every test scheme it induces
   postcomposition by `i` on the maps from the thickening. It intertwines
   the adjoint actions, transporting the acting point by `i`.
2. For every base morphism `b` from `U` to `S` and every model `V` over
   `S`, a model exists for the group over `U`. For any such model `W`,
   there is a unique comparison `W.X ≅ b* V.X` satisfying
   `IsRelativeVectorBaseChange`. A point of `W.X` can be converted into
   a point of `V.X` via the comparison and the map-pullback adjunction.
   Its kernel map must equal the kernel map for `W` followed by the first
   projection of the group pullback. These maps have the same source
   scheme since the thickening uses an absolute product.
   `PullEquivariant` requires equivariance on all tests with respect to
   the action obtained by `mappedModObj` for `Over.pullback b`.
3. For the identity base change, composing the comparison with
   `Over.pullbackId` gives the comparison for `GroupScheme.baseChangeIdIso`.
4. For two successive base changes `b` and `c`, start with a model `D` of
   the direct pullback group and a model `I` of the iterated pullback group.
   The direct comparison followed by `Over.pullbackComp` agrees with the
   comparison from `D` to `I` for `GroupScheme.baseChangeCompIso`, followed
   by the second comparison and the pullback of the first.

## Origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §1.1 pp. 8–9, §1.3.3 p. 11 and §2.1 p. 29, motivates the
relative Lie scheme and its action. The four properties are derived
requirements for the identity-kernel formulation. The projection formula
comes from the pullback of group points on the thickening. The coherence
isomorphisms are those used for group schemes in
`Langlands.AbelianScheme.Tate.BaseChangeCoherence`.
