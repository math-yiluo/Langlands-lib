# Unipotence along a translate of a normal unipotent subgroup

Let $C,D$ be components over a field $F$ of characteristic zero. Suppose
$l:C\to P$, $r:U\to P$ and $p:P\to D$ are homomorphisms of group schemes,
$U$ is unipotent and the image functor of $r$ is normal in $P$. For each
unipotent $x\in C(F)$ and each $y\in U(F)$, `UnipotentRadicalProductStatement`
asserts that

$$p(l(x))\,p(r(y))$$

is unipotent in $D(F)$. Unipotence of a point means that in every finite
dimensional algebraic representation its matrix differs from the identity by
a nilpotent matrix.

This is an algebraic input to unipotent induction in Arthur, *A stable trace
formula I*, §2, pp. 30–34. When $P$ is a parabolic subgroup of $D$, $C$ its
Levi component and $U$ its unipotent radical, the whole translate $l(x)r(U(F))$
gives unipotent points in $D$. The general form uses only normality and the
uniform bound on products of matrix differences supplied by
`MatrixRepresentation.hasUnipotentProductBound_of_isUnipotent`.
