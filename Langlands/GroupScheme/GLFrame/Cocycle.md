# Faithfully flat descent of transition matrices

Let `A` be a commutative `R`-algebra and let `x,y : A ⟶ S` be two
`R`-algebra maps. Write `C(x,y)` for the matrix of a left translation
from the point at `x` to the point at `y`. The structure `Cocycle A r`
requires that the matrices commute with every further `R`-algebra map
and that

\[
 C(y,z) C(x,y) = C(x,z).
\]

These are the usual double and triple overlap conditions in functor of
points form. For example, a pair of maps from `A` to `S` amounts to a
map from `A ⊗[R] A` to `S`. The order in the formula follows by acting
first with `C(x,y)` and then with `C(y,z)`. On the diagonal the formula
makes the invertible matrix idempotent, hence the identity.

`test S` specifies the ring map `R → S`. The operation `restrictAlg`
uses `GLFrame.restrict` with the equality of structure maps supplied by
the algebra morphism. A `Solution C P` gives, for each `x`, a frame
`b(x) : S^r ≃ S ⊗[R] P.M` commuting with these restrictions, with

\[
 b(y) = b(x) \circ C(x,y)^{-1}.
\]

`CocycleDescentStatement` asserts existence of a finite projective
`R`-module of constant stalk rank `r` with such a solution whenever
`R → A` is faithfully flat. There is no finite presentation condition
on this algebra. This file states the assertion.

The statement is an internal form of effective module descent for a
trivialized module. Its intended application takes the affine cover
given by a left GL torsor itself. Simple transitivity supplies the
matrices on pairs, and realizing them as above supplies the module
whose frames have the same transition maps. No trivialization over the
base is part of the input.
