# A two-block criterion for the sign at the origin

Let $P$ denote the two-block shape and $\delta_P^{1/2}$ its Levi half
character. For exchanged tuples $z,z'$ in that Levi,
`HasBlockSwapLeviOrigin` requires the function
$$
(s-1)\delta_P^{-1/2}(z)\,\mathrm{blockSwapLeviIntegral}(\psi,z,s)
$$
on a sufficiently far right half-plane to continue analytically to
every point with $\operatorname{Re}s\geq 0$, with value at zero equal to
$\delta_P^{-1/2}(z')\psi(\iota_P(z'))$. Here $\iota_P$ embeds the Levi.
The exchange condition compares the individual matrices by heterogeneous
equality. The application concerns equal ranks.

`hasClearedSwap_of_outer_origin` starts with an adelic argument and
uses `exists_normalizedCompact` to obtain source and target tuples
$X,Y$ and the same nonzero multiplier for the two values. Write
$X=M\iota(z)$ and $Y=M\iota(z')$, where $\iota$ inserts the two active
blocks and $M$ is the identity on them. This is possible by
`exists_adjacentLeviPair` because all other coordinates coincide.

Use the outer section at $M$ and the chosen compact point. For the
input, the determinant twist on the inserted Levi cancels the quotient
of half characters by `inv_leviHalfCharacter_mul_restrictionNormPower`.
For the integral, `datumPermutationOperator_adjacent_compact` gives
the two-block integral at the identity. `adjacentOuterSection_leviIntegral`
then supplies the same determinant twist at $z$. Both normalized
expressions retain the same inverse half character at $M$. Removing the
common multiplier now gives `HasClearedSwap`.

`hasOriginSign_of_levi_origin` assumes this two-block condition for
sections of two split-trivial realizations with equal positive-rank
cuspidal classes. `adjacentOuterSection_isSection` supplies precisely
such sections for common-class data. The preceding comparison and
`hasOriginSign_of_cleared` yield the sign at zero. The two-block
condition is a hypothesis of this reduction.
