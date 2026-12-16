# Constructing a principal triple from opposite simple vectors

Let \(p\) be a split pinning of an affine group scheme \(G\) over a field
\(k\), and write \(e\) for `principalPlus p`. For the pinned maximal torus,
`principalCocharacter p` is the sum \(2\rho^\vee\) of the positive coroots.
Positivity means strictly positive height for the pinned base. `principalH p`
is the tangent vector of this cocharacter composed with the inclusion into
\(G\). Write \(H\) for that vector.

`PrincipalRootBracketStatement` asks, when \(2\ne0\) in \(k\), for a vector
\(y_a\) of weight \(-a\) for every simple root \(a\), with
\[
 [e_a,y_a]=d(a^\vee)(1)
\]
in the ambient Lie algebra. The vector \(e_a\) is the one fixed by the
pinning, so the equation fixes the scale on the opposite line.

`PrincipalConstructionStatement` assumes that the root system is empty or
\(2\ne0\) in \(k\). It asserts all three properties below.

* Each root pairs with \(2\rho^\vee\) to give twice its integer height.
* On `principalGrade p n`, the bracket with \(H\) acts by \(2n\) in \(k\).
  This includes the entire toral space in degree zero.
* There exists \(f\) in degree \(-1\) satisfying `IsPrincipalTriple p H f`.
  In particular \(H\) is both toral and in the Lie algebra of the derived
  subgroup. With no roots the cocharacter sum is empty and the equations
  include the normalization \(f=0\).

The construction uses the expansion of the positive coroot sum in simple
coroots. The same coefficients on the normalized opposite vectors give the
expected \(f\), since the difference of distinct simple roots is never a
root. This separates existence from uniqueness under the stronger bound
on the characteristic.

## Source

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 (root heights and characteristic), §1.2
p. 9 (the principal triple attached to the pinning),
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The normalization, formula for the cocharacter and separation of the
existence statement with these hypotheses are derived formulations.
