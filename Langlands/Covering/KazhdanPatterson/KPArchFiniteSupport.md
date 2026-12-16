# Compact support of the finite adelic tensors

`KPArchRadial.finiteLinearTensor_compact` and `finiteCoverTensor_compact`
apply the compact box lemma of `KPTraceRestrictedTest` to the finite factors
of local families. In the linear case the factors agree with the indicators
of the levels almost everywhere in the cofinite sense. On the cover the
factors are genuine, equal to one on almost all lifted levels, and supported
over the corresponding linear levels away from finitely many places. Both
results assume compact support of the local tests.

At a point where the finite product is nonzero, every finite coordinate
lies under a nonzero local value. This uses finite multiplicative support,
which follows from the level condition and the restricted product condition.
For the compact box take the linear level wherever it is compact and
contains the projection of all nonzero local values. Elsewhere take the
image of the local closed support and adjoin the identity. The box is compact
and contains the linear coordinates of every such point extended by the
identity at infinity. Projecting the box to the finite linear group gives a
compact bound. For the covered tensor, pull this bound back by the proper
map `finiteProjection` of `KPArchAdelicAssembly`.

The auxiliary family `finiteCoverExtension` keeps the finite local tests
and uses `kpTraceTailUnit` at every infinite place. These auxiliary factors
have the required central transformation and value one at the identity.
`finiteCoverExtension_eval` applies `restrictedTensor_split` with infinite
component one to identify the restriction of this global tensor to the
purely finite subgroup with `finiteCoverTensor`. The argument only uses
algebraic evaluation of the auxiliary infinite factors.
