# Finite rational classes for a separable matrix norm

`TwistedNormClassesStatement` concerns an involutive automorphism θ of
GLₙ(E) over a nonarchimedean local field of characteristic zero. Write
Z(x) = x θ(x). For each index, the given set of matrices is empty or
consists of all x for which Z(x) has a specified separable characteristic
polynomial. Then each set admits a finite list of representatives for
rational θ-twisted conjugacy, with no repetitions up to that relation.
Coverage is an equivalence on the entire group, so an empty set must
have an empty list.

This is an internal finiteness statement for `Tempered.IsClassSystem`,
motivated by the description of a signed matching set via a norm
polynomial in `SignedNormChart`. It leaves the identification of that
set and the separability hypothesis to the application. The underlying
calculation uses cyclicity of a separable matrix to fix the norm up to
conjugation. The remaining ambiguity is governed by the units of its
finite étale centralizer algebra and their square classes and two-torsion,
as in `BaseChange.Unitary.SimilitudeRegularClassDescription.PowerClasses`.
