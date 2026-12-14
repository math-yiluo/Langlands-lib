# Reading the velocity of a unipotent representative

`cartanFlagVelocity` proves `CartanFlagVelocityStatement`.

Each negative label is a nonzero functional. Choose a real Cartan vector on which it is nonzero. Its complexification belongs to the zero root space, and the corresponding adjoint acts diagonally in the root basis. Applying the hypothesis on brackets to this test vector makes the selected negative coordinate vanish.

For a derivation killing the center, `exists_eq_ad_of_complex_derivation` supplies an adjoint representative $x$. Strict increase gives the preceding nonnegativity test. Subtract the weight-zero projection $t$ of $x$. The adjoint of $x-t$ strictly increases weights by the graded bracket property. Consequently the adjoint of $t$ both preserves each weight and strictly increases it, so vanishes. This leaves a strictly positive representative.

For each positive index $i$, choose $Y_i$ in the real Cartan with $\alpha_i(Y_i)\ne0$ and identify it with its complexification. Set the $i$-th output of $q(D)$ equal to the $i$-th coordinate of $D(Y_i)$ divided by $-\alpha_i(Y_i)$. At other indices the construction allows any test vector, using the field convention for inversion at zero. For $D=T\operatorname{ad}(b_j)$ the vector tested is $-\alpha_j(Y_i)T b_j$. In rows of weight at most that of $b_j$ only the diagonal entry can survive, and at a positive diagonal position the normalization gives one. Extending by the identity on the nonpositive columns therefore gives an upper map with identity graded map. Its determinant equals the determinant of its graded map.
