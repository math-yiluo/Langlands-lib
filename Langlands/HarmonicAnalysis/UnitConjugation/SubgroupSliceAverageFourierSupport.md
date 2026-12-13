# Spectral support for weighted averages on subgroup slices

`SubgroupSliceAverageFourierSupport` concerns an ambient distribution given
by averaging conjugates of a Schwartz–Bruhat function against a measure on
the quotient of the units by their center, with scalar weight $W(q)$ in
the inner integral. Suppose its pullback by the conjugation test pushforward
on $Γ × U$ factors as Haar on the subgroup times a slice distribution $T$.
Under the stated openness, closedness and transporter hypotheses on the
slice, the Fourier transform of the extension of $T$ by zero has support
in the closure of the full slice-unit saturation of a compact set.

This adapts `sliceAverageFourierSupport`. Tensor with a subgroup test of
integral one. The compact frequency set is the union of the Fourier supports
of the finite family from `exists_sliceAverageTestFamily`. For a test
vanishing on the closed saturation, Fourier symmetry and invariance under
conjugation give zero after integration against each translated family
member. For each quotient representative the weight factors out of the
ambient integral. The test pushforward identity and Fubini then reduce the
remaining integral to the vanishing just proved, for every subgroup element.
