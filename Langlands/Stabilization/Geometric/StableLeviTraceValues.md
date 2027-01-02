# Evaluation of the stable trace on measured Levi classes

Arthur, *A stable trace formula III*, §3, p. 41, Corollary 3.3, evaluates the stable trace on the cuspidal test obtained from the epsilon construction. Here the group carrying the Levi tests is quasi-split and its Hecke space has the chosen distribution basis and regular normalization. We use the compatibility of local Haar data with the lifts in that normalization.

`leviVector` first restricts the full Levi class to the central height domain and evaluates every stable basis element. If $g$ represents the restricted class, `leviVector_mk` identifies its basis values by applying the stable quotient linear forms to the equality of classes. For a member of [cuspidalLevi](StableLeviCuspidal.md) this gives one two-place representative working simultaneously for all basis elements, including singular ones.

`leviTrace` composes this vector with the linear extension `TraceExpansion.hatStable` from [OrbitalTraceValues](OrbitalTraceValues.md). Suppose the geometric expansion and splitting inputs in `TraceExpansion.StableInput` hold. If the trace test span contains the chosen cuspidal Levi products, `leviTrace_apply` evaluates the trace on `cuspidalLevi` as the sum of the stable orbital coefficients times the corresponding basis values. It applies `hatStable_apply` to the simultaneous representative and uses `geometricExpansion`.

More generally `leviTrace_representative` identifies this value with the residual trace on any representative belonging to the trace cusp space. Apply the cuspidal formula to that representative and compare the summands by `leviVector_mk`. This proves independence of the representative there. No independence of the arbitrary linear extension outside the represented subspace is asserted.
