# Trace norm decay of the selected main term

`selectedMain` proves `SelectedMainStatement`. Fix one label. The unitary
character defining the normalized action is trivial on the compact outside
level and smooth at infinity. Shift the infinitesimal character by the
negative differential of the twist, and multiply the away data by the
inverse character. The twist identity for selected subspaces identifies the
normalized span with the canonical span at these shifted data. Apply
`canonical_profile_bound` there.

Rapid approximation of the smooth compactly supported infinite factor now
gives `Profile.uniform_approximation`. Compress the normalized operators of
the approximating tests. By invariance of the selected space under the group
action, `compressed_rank` bounds their ranks by the dimensions of the
corresponding translate spaces. The estimate `compressed_error` charges the
integral error multiplied by the norm of the inverse central determinant,
since the frequency phase has norm one. This supplies the polynomial rank
and uniform error estimates of `main_approximation`.

The action is trivial on the lifted fixed heights. Thus the norm of the
actual compression is bounded by `frequencyMass`. For a requested power
$r$, apply `Profile.frequency_decay` at $2r$. Taking the larger of the
operator and approximation constants allows `Profile.norm_decay` to be
applied with $w=(1+\|p\|)^{-r}$. This proves trace class at every frequency
and the claimed rapid trace norm bound in every specified basis.

Finally use $r=\dim_{\mathbb R} A+1$ for integrability. The canonical
quotient has finite measure and is second countable, so each selected
Hilbert space is separable. Express its trace in a countable Hilbert basis.
The diagonal entries are integrable by `Slice.integrable_diagonal`, hence
their sum is almost everywhere strongly measurable. The majorants have
summable integrals on every finite set of labels. The constants may depend
on the label, so this argument gives no bound for an infinite sum over labels.
