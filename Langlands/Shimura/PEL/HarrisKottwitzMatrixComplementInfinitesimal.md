# Infinitesimal characters of compact-complement subrepresentations

Kottwitz's signature product and common infinitesimal character condition
appear in Section 1 of *On the λ-adic representations associated to some simple
Shimura varieties* (1992), printed pp. 655 and 657. A finite-dimensional
complement subrepresentation of the full compact-finite space inherits the
infinitesimal character at each positive-definite place.

`harrisMatrixCompactPlaceLieAction` defines the action on such a subspace in
the reversed matrix coordinates used by `harrisMatrixPlaceLie`. For a
skew-Hermitian matrix at a positive-definite place, the full real-form
exponential is supported away from the distinguished place and lies in the
compact complement. The orbit curve stays in the subspace. Its difference
quotients also lie there, and closedness of the finite-dimensional subspace
puts the derivative there. Every complex matrix is a complex linear
combination of two skew-Hermitian matrices, so the full Lie action of that
place preserves the subspace.

`HarrisMatrixComplementInfinitesimalStatement` compares this action with the
restriction of the full prescribed Lie action at the same place. The
placewise restriction theorem gives the common scalar on the full
compact-finite space. Inclusion of the finite-dimensional invariant subspace
intertwines the two Lie actions and their enveloping algebra actions, so the
same scalar acts on the subspace.
