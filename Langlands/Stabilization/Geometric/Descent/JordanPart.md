# Semisimple parts on component points

For the orbital classes in James Arthur, *A stable trace formula I.
General expansions*, §1, pp. 16–19, the semisimple part must make sense
on conjugacy classes modulo a central torus. This module proves the
underlying field calculation for `Component.HasSemisimplePart` from
`OrbitalClasses`. It assumes a commuting Jordan factorization whenever
one is used.

## Detection in a representation

`Component.linearAction` evaluates a rational point in a matrix
representation and regards the resulting matrix as an endomorphism.
Suppose $x=su$ with $s$ semisimple, $u$ unipotent and $su=us$. Write
$A$ and $B$ for their respective endomorphisms. By
`Component.semisimple_iff` the operator $A$ is semisimple over the base
field. Since $B-1$ is nilpotent and commutes with $A$, the equality

$$AB=A(B-1)+A$$

is an additive Jordan decomposition. The first summand is nilpotent
and commutes with the second. `jordanSemisimplePart_eq_of_decomposition`
therefore recovers $A$ from the action of $x$. Applying this in the
monomorphic representation from `exists_mono_matrixRepresentation`
proves `HasSemisimplePart.unique` by injectivity on rational matrices.

## Changing the representative

Restricting representations along a group homomorphism preserves the
conditions on both factors. The inner automorphism of a point gives
conjugation as a special case.

An induced central torus has multiplicative type. In a representation
restricted to it, `SemisimplePoints.isSemisimple_of_isMultiplicativeType`
gives semisimplicity at the geometric point obtained from a rational
point. Naturality of the affine matrix and the rational-to-affine
comparison in `JordanComponents.ClosedLift` identify this with the
geometric matrix condition on the embedded point. If $z$ is such a
central point, the product $zs$ acts semisimply as a product of
commuting semisimple endomorphisms over a perfect field. It commutes
with $u$, so $zx=(zs)u$ has semisimple part $zs$.
