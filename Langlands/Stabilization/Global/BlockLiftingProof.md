# Lifting a symmetric representative via the tensor transfer graph

The theorem `blockLifting` proves `BlockLiftingStatement` (module
`Langlands.Stabilization.Global.BlockLifting`) for all universe levels
`u`, `i`, `r`. The conclusion `A.Lifts e` is the inclusion of the range of
`A.imageAt e` in the range of `A.transfer e`, so the proof fixes a target
test `g` and constructs a source test with the same image.

**Common finite stage.** The hypothesis `HeckeAssemblyStatement`, applied to
the source levels `B.M` and the hypothesis that some symmetric source test
is nonzero at the identity, yields a finite set `U` of finite places beyond
which every restricted product `D.restricted τ B.M.K S u v` of source
factors lies in `D.symmetric τ`, hence in `D.space`. The
hypothesis `RestrictedHeckeStatement`, applied to the target Hecke data
`A.H e` with the levels `B.N`, yields a finite set `T` beyond which `g` lies
in the span of the restricted products `(A.H e).products (A.σ e) B.N.K S`.
Its central condition, that `ofInfinite (infinite z)` lies in the target
centre for each central `z`, follows from the field `centre` of
`HeckeData.SeparatedInfinity` (the field `B.N.joint`): it puts
`mix z 1` in the centre, and `mix z 1 = ofInfinite (infinite z)` by
`ofInfinite_eq_pair`. The proof works at the stage
`S = T ∪ (U ∪ B.bound)`, which contains all three bounds.

**One restricted product.** Let `g` be the restricted product of a joint
infinite factor `u` and finite factors `v p`. The hypotheses `B.joint.Lifts`
and `(B.place p).Lifts` give a source infinite factor `w` and finite factors
`t p` whose transfer rows equal the stable rows of `u` and `v p`. The
assembly bound gives a source test `f` with value the restricted product of
`w` and `t` at the stage `S`. In the tensor coordinates of `B.matrix` these
row equalities say that the factors match at every block of
`transferBlocks S`, so `MatchingFamily.matchesAt_tprod` gives matching of
the pure tensors at that stage, and `MatchingFamily.matches_includeAt`, with
the reference units outside the stage, gives matching of the included tests
`B.source.tensor` and `B.target.tensor`. The graph theorem
`MatchingFamily.Inputs.matches_iff` then identifies the class of the target
tensor in the stable quotient with the transfer of the class of the source
tensor. Applying the linear map `B.rows` to this equality and combining it
with the two evaluation formulas `B.source_eq` and `B.target_eq` gives
`A.transfer e f = A.imageAt e g`.

**Span induction.** The range of `A.transfer e` is a submodule and
`A.imageAt e` is linear, so induction on membership in the span
(`Submodule.span_induction`) extends the result from restricted products to
the given target test `g`.
