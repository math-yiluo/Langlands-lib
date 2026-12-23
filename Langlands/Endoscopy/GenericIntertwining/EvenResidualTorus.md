# The residual standard block of an even orthogonal Levi parameter

`EvenResidualTorusStatement` concerns a p-adic even orthogonal index of degree $2(m+1)$ and a representative of its tempered parameter, transported to the bottom Weil subgroup. The splitting is taken over the discriminant field, and the optional character of the index satisfies `IsDiscriminantCharacter`.

Consider a type D Levi with as many standard lines of restriction zero as the degree of the index. Specify a coordinate $l$ whose axis has restriction zero in the nonsplit case. For each bottom Weil element $w$, the statement supplies a torus value $t_0$. For any torus value $t$ agreeing with $t_0$ on the axes of restriction zero, the standard matrix at $(w,1)$ admits a triangularization indexed by those signed lines. Its diagonal is $t(a)$ multiplied by the splitting character at $w$ on the positive axis $e_l$ only.

This is the residual part of the standard diagonal calculation used in AGIKMS v3, Appendix A.6, Lemma A.6.1 for Proposition 1.7.2. Orthogonal parity forces reciprocal eigenvalues. The determinant is the discriminant character, so the exceptional pair of `EvenResidualDiagonalStatement` occurs precisely when the diagram sign is negative. The archimedean case is separate.
