# The image of a spanning crystalline comparison

`VirtualWitt.Comparison.SpanningFrame` packages an injective comparison
$\eta$ satisfying the action, period and one-step Frobenius equations whose
image spans the dual over the larger field $L$. Suppose the underlying
$L$-space is finite dimensional and the elements fixed by $\sigma^r$ lie
in the image of the smaller field $J$.

`SpanningFrame.mem_range` identifies the image over $J$ with the set of
functionals satisfying

$$
f(F^r z) = \sigma^r(f(\pi z)).
$$

Iteration of the one-step equation followed by the period equation gives
this identity on the image. Extract an $L$-basis from that image. For a
functional satisfying the identity, applying $\sigma^r$ to all its basis
coefficients leaves its values on $F^r z$ unchanged. Surjectivity of $F$
and uniqueness of coordinates then give coefficients in the image of $J$.

Consequently any two such frames have equal images. `SpanningFrame.transition`
identifies their sources through this common space. The equations of the two
frames imply that the transition respects the left action and commutes with
the twisted Frobenius. `VirtualDatum.PairedFrame.exists_transition_unit`
applies this to crystalline coordinates with a common unramified embedding.
The left action on the regular module forces the transition to be right
multiplication by a unit, independently of the two rational forms.
