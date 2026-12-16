# Triangular integrals for the matching operators

Let $P$ be a real or complex model of an infinite place and $e$ the corresponding matrix isomorphism `modelIso`. For local units $a,b$ write
$$
 t(a,b,z)=\begin{pmatrix} a & \sqrt{\|a\|\|b\|}\,z \\ 0 & b\end{pmatrix}.
$$
A `TriangleMatching` consists of a `MatchingOperator` $T$ for an even degree $n$ together with lifts $s(a,b,z)$ of $e^{-1}t(a^n,b^n,z)$ continuous in $z$. For every spherical test $f$ in completion coordinates and every additive Haar measure on the model field it requires
$$
 \int (Tf)(s(a,b,z))\,dz = \int f(e^{-1}t(a,b,z))\,dz.
$$
This includes equal diagonal entries. The regular semisimple matching property is part of the operator itself.

`nonempty_triangleMatching` constructs the two pieces simultaneously. In the real case the primitive roots and parity hypotheses force degree two. The powered triangular line stays in the polar chart, so the polar section gives continuous lifts. In the complex case use the continuous splitting. At either kind of place the transfer of the constant one function gives the weight, and the substitution is `radialRep` with exponent $1/n$ in model coordinates. Factoring the transfer as this weight times a single function value identifies the same operator in both the regular orbital formulas and the triangular formulas. The latter are `PolarSection.integral_triangle` and `integral_triangle_complexTransfer`.

`TriangleMatching.WithCenter` selects the triangular matchings whose operator also satisfies `MatchesCenter`. The construction in `nonempty_triangleMatchingWithCenter` uses the same weight and substitution identities with `MatchesCenter.of_real` and `MatchesCenter.of_complex` to get this scalar comparison. Forgetting the additional property yields `nonempty_triangleMatching`.

`nonempty_triangleMatchingWithDilation` also gives `MatchesDilation` for the very same operator. In the coordinates of $P$, dilation by $e^{ns}$ on the projected matrix induces dilation by $e^s$ on the substituted matrix. The weight takes only finitely many values over the lifts of a positive ray. To apply `KPArchDilation`, write the kernel character as a function of the root of unity in the first coordinate of a kernel element. Its image is therefore finite. The two earlier existence results follow by forgetting properties of this witness.
