# The even part of the full standard trace

`sumCircleTrace` takes the trace of each real Weil class on the unit circle
and adds the results with the Arthur dimensions as multiplicities. Conjugacy
invariance makes the choice of representative immaterial. `evenCircleTrace`
sends a function $f$ to $z\mapsto(f(z)+f(-z))/2$. This projection retains
the characters of even exponent and kills those of odd exponent.

`Presents.sumCircleTrace_eq` computes the trace from any presentation whose
embedding character is trivial on the unit circle. Reindexing a matrix preserves
its trace, so the trace of the sum of the row blocks agrees with the sum of the
two factor traces in the standard map.

For a `Discrete` sum, `Discrete.assembled` exhibits one presentation by the
model rows. On the symplectic side all powers are odd. On the orthogonal side
the plane powers are even and the lines constant. The projection of the total
trace for this presentation is therefore the orthogonal trace computed in
`ProductRealAngularTrace`. Applying its signed spectrum criterion proves
`Discrete.evenCircleTrace_iff` directly in terms of the formal sum.
`Presents.evenCircleTrace_iff` then gives the same criterion for the projected
sum of the two traces in **every** presentation with the stated restriction on
the embedding character. This argument does not require a choice of orientation
or a uniqueness theorem for the two factors.
