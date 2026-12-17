# Constant Weyl group action on the regular cover

`Langlands.Ngo.toralRegularAction` packages the restricted translations of
`ToralWeylAction` with their identity, multiplication and projection laws as a
`Langlands.GroupScheme.ConstantFinite.Action`. This is a left action over the
regular quotient. Its translation graph has the translated point in the first
projection.

`Langlands.Ngo.toralRegularTorsor k P b hk` uses the finite étale surjection
and graph coproduct proved by `toralRegularTorsorGraph` to express the split
covering of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §1.1, printed pp. 8–9, as a left
`FppfTorsor` under the finite constant Weyl group scheme. Its underlying
object is `Over.mk (toralRegularCover k P)` and its action is the `modObj`
of `toralRegularAction`. Étaleness gives flatness and local finite
presentation. The constructor `ConstantFinite.Action.torsor` uses the graph
coproduct to show that the internal action comparison is an isomorphism.
