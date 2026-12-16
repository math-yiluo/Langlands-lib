# Constant finite groups and the coproduct criterion for fppf torsors

`Langlands.GroupScheme.ConstantFiniteTorsorStatement` concerns an arbitrary
scheme `S : Scheme.{u}` and finite group `G : Type v`. It uses the specific
constant scheme, group operations and comparison isomorphism defined in
`Langlands.GroupScheme.ConstantFinite` and
`Langlands.GroupScheme.ConstantFiniteBaseChange`.

* `group S G` is finite and étale. Its sections `sectionHom S g` form a
  coproduct cocone in schemes. On any `Y` over `S`, their constant points
  preserve the identity, multiplication and inverses.
* For every morphism `b : T ⟶ S`, `groupIso b G` identifies the group over
  `T` with the base change of the group over `S`. It sends the constant
  point on the pullback of `Y` to the pullback of the original constant point.
* Given `f : X ⟶ S` and an `Action G f`, the internal action `A.modObj`
  on `Over.mk f` restricts to the specified `A.a g` on each copy of `X`.
  The translations satisfy `A.a (g * h) = A.a h ≫ A.a g`. For every `b`,
  forming the internal action from the pulled-back translations agrees via
  `groupIso b G` with applying `mappedModObj` to the internal action.
* Suppose in addition that `f` is flat, locally of finite presentation
  and surjective, and `A.GraphCoproduct` holds. The latter means that the
  maps `(A.a g, id)` make `X ×ₛ X` a coproduct of copies of `X` in schemes.
  There exists an `FppfTorsor (group S G)` whose object in the slice equals
  `Over.mk f` and whose action transported along this equality equals
  `A.modObj`. The covering and graph assumptions apply only to this last
  assertion.

`A.torsor h` constructs this bundle directly from the graph hypothesis `h`
and the three morphism properties. It uses `A.isIso_leftSMul h` for the
invertible shear required by `FppfTorsor`. Its scheme over the base, structure
map and internal action are definitionally the original ones, as recorded
by `torsor_X`, `torsor_hom` and `torsor_action`.

This internal criterion combines the finite coproduct and base change
calculations with the definition of an fppf scheme torsor. The choice of
translated coordinate in the graph is forced by the left shear
`(m,x) ↦ (m • x,x)`. The statement uses no hypotheses on root systems,
geometric fibres or a particular quotient construction.
