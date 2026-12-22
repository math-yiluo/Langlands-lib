# Cancellation before separation into faces

In the ramified case of Waldspurger §5.4, the sum can be translated
before evaluating the individual face integrals. `CompactAction` specifies
a compatible action on the centralizer and the covering group for one
integral element of the ambient adjoint torus. It requires that its Lie
map on the common Levi induce the indicated action after taking the
differential of the covering. It makes no choice of representatives.
`correction` pulls rational conjugacy in the image back to the Levi
and uses the inverse of the resulting element to correct the translated
point.

`IntegralFamily.transferred` collects the face terms at each covering
representative, retaining the scalar of each twist. `weighted_zero`
uses a shifted class to obtain a permutation of those representatives.
The correction and `IntegralFamily.total_eq` preserve their total
weighted integrals. The Lie factor is multiplied by the character of
the same torus element. Reindexing the finite sum now gives zero
whenever this character value differs from one. `zero_of_character`
applies the result to the transferred sum under the comparison hypothesis.

`ramified` obtains such an element from a nontrivial inertia action on
the barred pinning, using the induced torus coordinates. It assumes
compatible lifts for the integral torus elements and the compact unit
normalization on the original stabilizers of the chosen twist. The
argument needs neither a lift on every face separately nor any extra
normalization of the stabilizer measures on the faces.
