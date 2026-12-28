# Central diagonal matrices and the level centralizer

`AtLevel L S` identifies the regular matrix of a parabolic pair with
`splitMatrix` of the integral level of $L$. `AtLevel.of_flag` verifies
this when the flag labels are the negatives of the level exponents.

For any ordered pair $i<j$ of positions, except opposite positions in
type D, `pair_test` finds a positive coroot whose dot product with $x$
is positive exactly when the exponent at $i$ exceeds the exponent at
$j$. For the linear group use $e_i-e_j$. The other cases follow from
`BC.Transporter.pair_coroot` and `Even.BasedTransport.coroot_of_pair`.
Testing $x$ and $-x$ detects equality. When the level exponents agree,
the coroot belongs to the Levi, so it annihilates the entire integral
split centre. This proves `central_eq` on the indicated pairs in either
order.

`AtLevel.split` applies `Grading.mem_split_iff`. A Lie algebra matrix
commuting with the level can have nonzero entries only at pairs of
equal level exponents. Thus a central diagonal matrix commutes with
every such matrix once the exceptional pairs are handled. Membership in
the real Lie algebra and fixedness under the Cartan anti-involution
are separate hypotheses of this criterion.

`AtLevel.of_form` supplies both from `FormLie.grading` when the exponents
of central cocharacters are opposite under the form permutation. In
type D it assumes unit coefficients, trivial scalar involution and that
each position is reflected or fixed. At a reflected position the form
equation gives twice the antidiagonal entry equal to zero. At a fixed
position the exponent equals its negative, hence agrees with the
exponent at the reflected position. These arguments derive
`SplitMatrices` without imposing equality on the opposite level fibres
of a split residual plane.
