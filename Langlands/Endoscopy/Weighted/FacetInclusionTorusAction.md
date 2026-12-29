# The toral action of the pointwise stabilizer of embedded grades

## A common torus representative

`InclusionTorusActionStatement` concerns a single field and an inclusion
`i : U.Inclusion U₀` at a rational position `v`. It uses the data and
hypotheses of `InclusionCentralizerStatement` in `FacetInclusionCentralizer`,
with no distinguished depth. In particular the rank of the common character
lattice is at most `N`, the residue characteristic satisfies `WaldspurgerGood N`,
both transports are invariant for the given Euclidean coordinates and both
`v₀` and `v` are positions for each transport.

Suppose `y` in the enclosing full fixer fixes the images of all the smaller
grades, pointwise. The assertion asks for one element `b` of that same
enclosing full fixer such that

* the geometric point underlying `b` is `Y₀.C.point h` for a point `h`
  of the pinned torus over the separable closure, and
* `b` and `y` act identically on every enclosing grade.

Here `geometricPoint` in `FacetOriginModel` extends a rational point to the
separable closure. The chart's `point` includes conjugation by its chosen
geometric conjugator. Thus the requested rational point lies on the chart
torus. There is no requirement that `y` itself be toral or that its image
in `Z₀.H` agree with that of `b`.

This is an internal sufficient condition suggested by the shared torus in a
chart inclusion. If `b` lifts along the inclusion to `x` in the smaller
fixer, then `embed_action` and injectivity of extension by zero force `x`
to fix every smaller grade. At any specified enclosing depth its action
agrees with that of `y`, giving the correction in `InclusionCentralizerStatement`.
This route seeks the same representative at every depth and can also serve
comparisons that require a lift fixing the base position. The torus assertion
itself is stated here without proof.

## Why the toral grades are fixed

`Transport.Restricts.toral_mem_range` uses the range criterion for
`includeGrade` from `FacetGradeRestriction`. The underlying function of
`gradeEmbedding` is the same extension by zero. A vector lies in its image
when all the root entries outside the smaller root set vanish. A purely
toral vector satisfies this condition because all its root entries vanish.
The toral coordinate needs no restriction since the character lattice is
shared. `Inherited.At.Inclusion.fixes_toralGrade` then substitutes a
preimage under this embedding into the pointwise fixation hypothesis.
