# The common character of an exceptional pair

Write $\nu=|\cdot|^{1/2}$ for the positive half power of the residue-normalized absolute value. `IsRankTwoExceptionalPair χ η` says that the entries of $\chi$ are $\eta\nu$ and $\eta/\nu$ in either order. These parameters give an internal reduction of the square-character alternative in `KPRankTwoPrincipalSeriesStatement`.

The proof uses the real-power character of the scalar embedding into $\mathrm{GL}_1$ to construct $\nu$ with open kernel. Its square is the normalized absolute value and it is trivial on roots of unity. If the ratio of two smooth characters is the normalized absolute value, multiplying the second by $\nu$ gives a smooth common twist $\eta$. For the inverse ratio the same argument applies with the entries exchanged. Their product is $\eta^2$, and each restricts to $\eta$ on $\mu_n$ for $n>0$.

`rankTwo_scalar_of_embedding` compares the scalar actions on a nonzero vector and its image under the embedding. Thus the scalar character of an irreducible exceptional target is $\eta^2$. The theorem `IsRankTwoExceptionalTarget.parameters` distinguishes whether $\eta$ is nontrivial on $\mu_n$. In that case the square-character alternative holds. Otherwise both parameters are trivial on $\mu_n$, as required to realize them on the covered torus.
