# Holomorphic descent through a surjective operator

Let \(B\) be a holomorphic family of continuous linear operators from a complex
normed space \(E\) to a complex Banach space \(F\), parametrized by a complex
normed space \(X\). Suppose \(S : F \to E\) is a continuous linear right inverse of
\(B(x_0)\). `localRightInverse B S z` is \(S \circ (B(z) S)^{-1}\), where the inverse
is the ordinary inverse when \(B(z) S\) is a unit of the Banach algebra of
operators on \(F\) and zero otherwise.

`exists_analyticAt_rightInverse`: the endomorphism \(B(z) S\) is the identity at
\(x_0\). Completeness of \(F\) makes the units open and inversion analytic, so
\(B(z) S\) is invertible on a neighbourhood. The family \(S (B(z) S)^{-1}\) is
holomorphic at \(x_0\) and is a right inverse of \(B(z)\) near \(x_0\).
Completeness of \(F\) is essential. On finitely supported sequences with the
\(\ell^2\) norm, \(B(z) = I - zT\), with \(T\) the right shift, has right inverse
\(I\) at \(0\). It is not surjective for any \(z \ne 0\).

`exists_analyticAt_rightInverse_of_surjective`: when \(F\) is finite dimensional,
surjectivity of \(B(x_0)\) supplies a continuous right inverse.

`exists_analyticAt_descendedOperator`: for finite-dimensional \(F\), let \(A\) be a
holomorphic family at \(x_0\) with values in operators \(E \to G\). Suppose
\(A = M \circ B\) on a punctured neighbourhood of \(x_0\) and \(B(x_0)\) is
surjective. Then the family \(A \circ R\), built from the local right inverses
\(R\), is holomorphic at \(x_0\) and agrees with \(M\) on a punctured neighbourhood.
So \(M\) extends holomorphically across \(x_0\).

The proof agrees with the local holomorphic-section argument for normalized
intertwining operators in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
§I.8, p. 634, and §III.2, pp. 653–654
(`moeglin-waldspurger-1989-residual-spectrum`). Surjectivity of the normalized
operators on their specified images is a representation-theoretic input when
applying this argument on finite-dimensional compact isotypic spaces.
