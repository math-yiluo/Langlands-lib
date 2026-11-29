# Full-source Bruhat summands as intrinsic Levi Eisenstein series

The full-source summands in Delorme’s (4.2)–(4.3) are indexed by minimal Weyl representatives whose source intersection is the inducing parabolic itself. Let \(L\) be the target intersection index and \(J\) the outer target index. The summand is a relative parabolic Eisenstein series in \(M_J\). When \(L<J\), the inducing parabolic of this series is proper in \(M_J\). See §4.1, pp. 16–17, of [On the spectral theorem of Langlands](https://doi.org/10.1016/j.aim.2023.109107).

`fullSourceIntertwiningValue_eq_twist` identifies the actual intertwining integral in the piece. The source inclusion is the identity, and the constant term along the source radical fixes the inducing form. The resulting integral is the twist of the normalized intertwining operator for the original source and the target intersection. The normalized value is invariant under the target intersection quotient subgroup.

`fullSourceBruhatLeviRestriction` uses the inverse image of the ambient compact in \(M_J\). Its maximality and ambient Iwasawa coverage give Iwasawa coverage in the Levi. On evaluating the summand at a Levi point followed by a fixed right compact translate, reindexing the rational cosets and restricting the twist give the actual intrinsic Eisenstein series. Its inducing function is the restriction of the normalized intertwining value at that translate, and its parameter is the restriction of the Weyl-transported parameter. The output includes the Weyl isomorphism of Levis and the inner parabolic factor used to restrict parameters.

This is an equality of series expressions using their defining sums. It supplies the formula on the regular convergence chamber for comparison with meromorphic continuations.
