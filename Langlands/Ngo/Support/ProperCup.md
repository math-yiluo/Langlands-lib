# Shifted morphisms and cohomology of proper schemes

Fix a prime $\ell$ and a field $K$ of positive characteristic different
from $\ell$. For a separated scheme $X$ of finite type over $K$, let
$\mathbf 1_X$ be the tensor unit in `Langlands.Geometry.Perverse.Db ℓ X.left`,
the bounded constructible category with condensed $\overline{\mathbb Q}_\ell$
coefficients. The definitions in `Langlands.Ngo.Support` use
$$
\texttt{cupGroup}(X,i)=\operatorname{Hom}(\mathbf 1_X,\mathbf 1_X[i]),
\qquad \texttt{cupRing}(X)=\bigoplus_i\texttt{cupGroup}(X,i).
$$
Multiplication is shifted composition as in `Langlands.CategoryTheory.ShiftedEnd`.
For $h:Y\to X$, `cupPullback` is the unital ring map induced by derived
pullback with the monoidal unit comparison. Its degreewise map is `cupMap`.

For proper $X$, `properCupEquiv` is an additive equivalence to
`Langlands.Ngo.Counting.compactGroup ℓ X i`. First `cupShift` writes a
class as a map $\mathbf 1_X[-i]\to\mathbf 1_X$. With $a_X:X\to\operatorname{Spec} K$,
`cupSource` identifies the source with $a_X^*(\mathbf 1[-i])$. The
adjunction $a_X^*\dashv Ra_{X!}$ for proper $a_X$ gives a map from
$\mathbf 1[-i]$ to $Ra_{X!}\mathbf 1_X$. The inclusion into the ambient
derived category commutes with shifts, giving the stated compact group.

`ProperCupStatement` asserts contravariant functoriality of `cupPullback`,
its formula on homogeneous inclusions via `cupMap`, and compatibility of
`properCupEquiv` with `compactMap` for proper morphisms of proper schemes.
The comparison is additive. The statement makes no claim of scalar
compatibility or of a Künneth formula.

The construction expresses the proper identification $f_!=f_*$ used in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.5, p. 118, in
the form needed to use cup products in the projective case of Proposition
7.5.1, pp. 122–123.
