# Recovery of a finite Levi slice from compact tests

`leviCompactSection` evaluates a continuous Levi function at the right
translates of a fixed Levi point along a continuous parameter map. It
packages the result as a continuous function of the right parameter so
that a linear test can act on it.

`slice_mem_of_separating_tests` recovers a continuous identity Levi slice of a
\(K\)-finite scalar function from linear tests in its right compact coordinate.
This is the finite-dimensional step that permits compact averaging when
checking preservation of coefficient images in the scalar model of induction.

Right compact translates of the slice lie in the finite-dimensional space
`sliceSpan`. Interpolation in that space expresses the continuous functions
of the compact coordinate, as the left Levi coordinate varies, in the span
of their values at finitely many left Levi points. On this second
finite-dimensional space, evaluation at the compact identity is a finite
linear combination of any separating family of tests. Applying that
combination with the left Levi coordinate free recovers the original slice
as a finite linear combination of the tested Levi functions.
