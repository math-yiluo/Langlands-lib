# Null homotopies into a coinduced complex

`Comparison.NullAt` extends the degreewise null homotopy equation of `CochainNullHomotopy` to a comparison $f:A\to I$ of two possibly different complexes. This form permits the source to include a tensor factor carrying directions of a Lie ideal.

Suppose $A$ is exact in positive degrees, the terms of $I$ are injective and $f$ kills degree-zero cycles. In degree zero the map factors through the first differential by injectivity. Inductively the preceding homotopy equation, after composition with the differential in $I$, shows that subtracting the known homotopy term from $f$ gives a map vanishing on the preceding image. Exactness makes this the kernel of the next differential. Extending from its range gives the next homotopy term. `NullAt.boundary` evaluates an equation on a cycle, leaving only a boundary.

For `NullAt.adjoint`, suppose $J$ is termwise coinduced from $I$ with counits $c$, and $t$ maps the restriction of $B$ to $A$. Given $g:B\to J$ satisfying $cg=ft$, each homotopy operator for $f$ can be precomposed with $t$ and lifted through the corresponding adjunction. Both differentials commute with the comparison maps, so the desired equation holds after composing with the counit. Uniqueness in the adjunction proves it in $J$. No exactness condition on $B$ is used.
