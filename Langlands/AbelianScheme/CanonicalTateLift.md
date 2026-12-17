# The canonical Galois-equivariant lift on geometric Tate spaces

Let \(k\) be a finite field, \(P\) a commutative group scheme over \(k\)
and \(q:P\to A\) a flat surjective homomorphism locally of finite
presentation onto an abelian variety, with affine scheme-theoretic kernel.
`Langlands.AbelianScheme.CanonicalTateLiftStatement` asserts the existence
of \(N>0\) and a homomorphism \(a:A\to P\) over \(k\) with
\(q\circ a=[N]_A\). For **each** such pair, every algebraic closure
\(K/k\) and every prime \(\ell\) invertible in \(k\), the map
\[
  N^{-1}T(a):T(A)\longrightarrow T(P)
\]
is the unique Galois-equivariant linear section of \(T(q)\).
In particular it is independent of the pair.

The definitions in `Langlands.CommGroupScheme` use the base change of
the group schemes to \(K\). For `geometricTateSpace` the functor \(T\)
takes the prime-adic Tate module on \(K\)-points, rationalizes it and
extends scalars to `PadicAlgCl ℓ`. The induced map is `geometricTateMap`.
For \(\sigma\in\operatorname{Gal}(K/k)\), `geometricTateAction` acts on
points of the model by precomposition with \(\operatorname{Spec}(\sigma)\)
and extends linearly, fixing coefficients. `IsEquivariantTateSection`
requires both the right inverse identity and commutation with all these
actions.

This is the conclusion of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 7.5.3, printed pp. 123–124, extended from the
canonical quotient of a smooth connected commutative algebraic group
to fppf abelian quotients with affine kernel. The broader formulation
is motivated by descent of a Frobenius polynomial vanishing on the
kernel. Its action on the abelian quotient is invertible up to a positive
integer, so equivariance for Frobenius already determines a section.
