# Level invariance of the covering tensor operator

`KPTraceCoverData.TameFixed` means that each vector in the image of the
operator is fixed at every tame finite place outside the chosen set $S$ by
the lift of the maximal compact subgroup from `tameSplit`. The action is
through the twisted local embedding, as in `tameWordIsolation`.

`TameOutside.fixed` proves this property for a `kpTraceTensorOperator`
attached to the normalized split average of a tensor with the stated
outside units. The argument proceeds in three steps.

1. `tail_level` uses the explicit formula for `kpTraceTailUnit`. A point of
   its support projects into the integral subgroup. Factoring the point
   into a coefficient and a section value gives the support condition for
   `kpTraceLevelUnit`.
2. `TameOutside.left` writes the adelic element as an image under `coverMap`
   and uses `restrictedTensor_coverMap`. Left translation by a local level
   element changes only one coordinate. The unit there is left invariant
   by `kpTraceLevelUnit.left`, and multiplication by a scalar preserves
   that identity.
3. `kpTraceNormalizedSplit_translate` absorbs the first component of the
   translation by left invariance of Haar measure. This transports the
   symmetry to the split average. `traceLocalEquiv_embedding` and
   `traceLocalEquiv_level` identify the action and subgroup, so the last
   clause of `kpTraceTensorOperator` yields the conclusion.
