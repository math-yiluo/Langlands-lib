# The cyclic induction transfer factor over a split algebra

`CyclicInductionSplitFactorStatement` concerns an algebra
\(E \simeq F^d\) with the cyclic generator acting by the shift on the
split factors. Suppose that a unit \(e_0\) has eigensign
\((-1)^{m(d-1)}\) under this generator. If the restriction of an upper
element is regular semisimple, \(e_0\) times the cyclic product of
resultants is the image of a unit of \(F\).

The proof uses the transformation of the resultant product under the
generator. The eigensign of \(e_0\) cancels that transformation, so the
product with \(e_0\) lies in the fixed subalgebra. Evaluating at the
first split factor identifies the resultants with those of the
characteristic polynomials of the standard Levi blocks. Their product
is nonzero because the regularity of the restriction makes the block
polynomials pairwise coprime. The evaluation of \(e_0\) is a unit, so
the scalar in \(F\) is nonzero.

Consequently, a trivial character of \(F^\times\) gives phase one.
Combining this with `algebraInductionDiscriminantRatio_splitLevi`
identifies the full transfer factor with the square root of the
absolute relative parabolic discriminant. The phase calculation uses
Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean
Fields)*, Lemma 7.4 and §7.5 (printed pp. 165–166). The split
archimedean comparison in §7.7 (printed p. 169) uses the trivial local
character and ordinary parabolic descent.
