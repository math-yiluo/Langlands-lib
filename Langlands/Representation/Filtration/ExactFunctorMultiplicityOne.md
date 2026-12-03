# Unique constituents detected by a multiplicity-one exact image

Suppose \(A\) is a finite-length smooth representation and \(J\)
is an exact functor between smooth representation categories.
Let the irreducible test representation \(T\) occur once in \(J A\).
If \(D\) is an irreducible constituent of \(A\) and \(T\) occurs
in \(J D\), then \(D\) occurs once in \(A\), and every irreducible
constituent of \(A\) whose image contains \(T\) is isomorphic to \(D\).

Apply \(J\) to a composition series of \(A\).
`exactSmoothImageGradedIso` identifies each resulting grade with
the image of its original grade. `grade_multiplicities` gives a
nonnegative count of \(T\) in each image grade, with total one.
Any copy of \(D\) in the original series gives a positive count,
since its image contains \(T\). The same holds for any other
constituent detected by \(T\). There is at most one grade with
positive count, so exactly one original grade is isomorphic to
\(D\), and all detected constituents are isomorphic to that grade.

The criterion is derived from the exact image filtration and
Jordan–Hölder additivity. It applies to the normalized Jacquet
functor and the inducing representation as the test object.
