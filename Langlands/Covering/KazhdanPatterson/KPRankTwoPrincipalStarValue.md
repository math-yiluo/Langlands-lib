# Character criterion for an ordinary principal-series lift

`IsRankTwoPrincipalStarValue` is a pointwise condition derived from
`IsKPCharacterLift` in rank two with determinant twist zero. Write $P$ for the
index of the $n$-th powers in $F^\times$. For a pair of characters $\chi$ of
$F^\times$, a matrix $x$ with $x^n$ regular semisimple, and a proposed character
value $a$ at the corrected star lift of $x$, the condition is the following.

* When $x=g^{-1}\operatorname{diag}(d)g$ with distinct $d_i^n$, the product
  $\Delta(x^n)a$ equals $P$ times `rankTwoWeylNumerator` at $d$ if both
  characters are trivial on $\mu_n(F)$, and equals zero otherwise.
* When $x^n$ is nonsplit, $a=0$.

`rankTwo_split_of_regular_power` covers the remaining possibility of a split
regular power by diagonalizing $x$ in the same basis. The Weyl factor is
positive, giving uniqueness of the specified value.

## Proof of the criterion

`rankTwo_regular_of_power` passes to the splitting field of the characteristic
polynomial of a regular power. Diagonalizing the power there gives diagonal
units, so the same-basis result gives a diagonalization of the root with
distinct entries. Separability descends to the original field. This argument
uses the splitting-field diagonalization method of `KPCoprimePowerStarSign`.

For characters with open kernels, `rankTwoLinearPrincipal_transform` chooses
ordinary values by `rankTwoLinearPrincipal_character`. Regularity just proved
makes them valid throughout every required power fibre. Applying
`rankTwo_lift_sum_split` and `rankTwo_lift_sum_nonsplit` computes the transform
under the primitive-root, Hilbert-pairing and diagonal cocycle hypotheses.

`isKPCharacterLift_rankTwoLinearPrincipal_iff` assumes irreducibility of the
ordinary principal series and a genuine irreducible admissible cover
representation. In one direction `IsKPCharacterLift.hasCharacterValue_star`
gives the computed value on the cover. Conversely, uniqueness identifies
any cover character satisfying the pointwise condition with the transform,
and multiplying by the positive discriminant factor recovers the full lift
identity. This criterion does not assert existence of a matching cover
representation.
