# Detecting the Lie lattice at a finite unramified stage

Let $F$ be a nonarchimedean local field and let $\Omega$ be its separable
closure. `RationalLie.towerImage` sends a Lie vector over an intermediate
field $E$ to its image over $\Omega$, using the canonical identification
of Lie kernels after base change. It is semilinear for the inclusion of
$E$, agrees with direct extension on vectors from $F$, and transports an
adjoint translate of such a vector by the corresponding `towerPoint`.
For an affine group locally of finite type this map is injective.

For a smooth integral model $B$ and a finite unramified stage $Q$,
`towerImage_mem_iff` identifies the inverse image of the geometric lattice
with the Lie lattice of the base change of $B$ to the integers of $Q.K$.
Expand the vector in the scalar extension of an integral basis for $B$.
The geometric coordinates are exactly the images of its coefficients.
`Q.integral_iff` detects their integrality at the stage, so the original
sum lies in the stage lattice. Conversely, induction on the base change
of the lattice reduces to extension of integral vectors and multiplication
by integral coefficients.

For the Levi model of `LocalLevi.ToralModel`, `stage_diagonal_mem` applies
this test to a stage point diagonalizing a rational vector. Nonnegative
valuation of every toral coordinate suffices, by `toral_mem` and
compatibility of the Lie kernel identification with the torus inclusion.

These are derived lattice comparisons for the calculation with a single
exceptional pair of roots in Halleck-Dubé, Lemma 16.21, pp. 159–160.
They let one check a stage vector in split geometric coordinates before
working with the integral cosets at that stage.
