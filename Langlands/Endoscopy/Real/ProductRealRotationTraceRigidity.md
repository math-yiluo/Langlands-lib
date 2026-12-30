# When the regular elliptic values determine all orthogonal lifts

Fix a bicontinuous rotation model, its complex chart, a measure on the connected slice, row extensions and a weight $b$. Write $S$ for `regularLocus` and $\delta$ for the homeomorphism `negativeCoset` from the slice onto the determinant $-1$ component. For a family $W$ of orthogonal lifts, `RealizesRegular` requires some array $V$ for which `extendRegular b V` gives densities for the orthogonal trace transform at $-1$ on every test and every sign. Only the values of $V$ off $\delta(S)$ enter this condition. The choice of $V$ can depend on $W$.

Assume orthogonal blocks, existence of an ordered presentation and bijectivity of the support signs. The latter is supplied by `supportSigns_bijective` under the discrete matching hypotheses. For each oriented class $X$ put

$$c_X(g) = \operatorname{regularEntry}(b,\operatorname{supportSigns}(X),\delta(g)).$$

Here the signs and the coset element are passed to `regularEntry` by their underlying values. `realizesRegular_iff` identifies the condition on $W$ with `HasTraceRestriction` for every row. Each lift is transported to the semidirect product, and its oriented trace at $-1$ must have a global density agreeing almost everywhere with $c_X$ for the measure restricted to $S$.

* In one direction `traceTransform_recoverTrace` extracts the global density by finite Fourier inversion. On $S$, `recoverTrace_regularTransform` gives $c_X$ pointwise.
* Conversely choose the row densities and use their alternating transform, transported by $\delta^{-1}$, for $V$. On $S$ the finite family agrees simultaneously with the prescribed rows almost everywhere, and `regularTransform_eq_alternating` identifies the transform there. On the complement the chosen array is used directly. The two restricted equalities combine to a global almost everywhere equality. Multiplying through the finite sums by each test and using `traceTransform_density_iff` proves the integral identities, including integrability.

`existsUnique_realizesRegular_iff` says that a unique family exists exactly when some family exists and every $c_X$ fails to vanish almost everywhere on $S$. For necessity, if a single row admitted another lift one could replace that row using `liftEquiv` and still obtain a realizing family. Now apply `existsUnique_traceRestriction_iff` to that row. For sufficiency, `HasTraceRestriction.unique` identifies the lifts one row at a time. This conclusion concerns the family of lifts. The theorem leaves both existence and the nonvanishing condition open.
