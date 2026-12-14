# Frobenius-compatible comparisons for virtual twists

`Comparison.Frame` packages a comparison respecting the action and descent with bijective scalar extension, injective underlying map, spanning image and one-step Frobenius compatibility. It imposes no condition on forms.

`VirtualWitt.nonempty_frame` works on a given virtual twist, with a realization constructed from finite Dieudonné data. It assumes there is an action- and descent-compatible comparison whose scalar extension is bijective. It then obtains a frame, possibly with a different underlying map.

The virtual Frobenius comes from a rational automorphism, so pullback is invertible. Choose a basis of the integral module. `FiniteSource.period` identifies the images of the corresponding lattice under iterated Frobenius and virtual pullback, using `rational_frobeniusP` to identify the latter map. Thus `Comparison.witt_fixed_span` gives a spanning family of fixed comparisons. `Comparison.exists_frame` selects one with bijective scalar extension and proves the remaining frame properties.
