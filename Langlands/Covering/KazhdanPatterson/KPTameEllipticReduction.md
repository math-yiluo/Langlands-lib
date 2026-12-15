# Reduction of the nonsplit unit comparison to regular elliptic elements

`KPTameEllipticUnit` is the restriction of `KPTameNonsplitUnit` to regular
elliptic $g$. More explicitly, over a characteristic-zero nonarchimedean
local field $F$, take a positive rank and a topological Jordan decomposition
$g=su$ with $s,u$ integral invertible, $g$ regular elliptic and $g^n,u$
regular semisimple. Suppose $s^n=xI$ for a unit $x$ which is not an $n$th
power in $F$. For any character $\chi$ of $F^\times$ trivial on units with
kernel the norm subgroup of the radical field of $x$, the required relative
comparison at the standard maximal compact has weight $\chi\circ\det$ and
coefficients $\Delta(u)z(g),\Delta(g)$. Here $\Delta$ is the Weyl factor
and $z(g)$ is `kpStarSign` for even $n$ and one for odd $n$.

`KPTameEllipticReduction` says that this elliptic assertion in all positive
ranks implies `KPTameNonsplitUnit` over the same field for nonzero $n$
coprime to the residue characteristic with a primitive $n$th root of unity
in $F$. It is a consequence of Levi descent and compatibility of the star
sign with integral blocks.

## Proof of `kpTameEllipticReduction`

Use strong induction on the rank. Regularity of $g^n$ implies regularity of
$g$. The assumed assertion covers the elliptic case. Otherwise
`kpIntegralLeviConjugator` gives a change of basis $t$ with unit determinant
putting $s$ and $u$ simultaneously into integral blocks of smaller ranks,
since both commute with $g$. The conjugate of $g$ is their blockwise product.

`jordan_block` passes the Jordan decomposition to each block. It uses
injectivity of the Levi embedding for the finite-order and commutation
identities, and continuity of the parabolic Levi projection for the limit of
successive residue-characteristic powers. `scalar_block` restricts the
scalar power identity to the diagonal blocks. Regularity also passes to each
block, so induction gives all the block comparisons with the same $x$ and
$\chi$.

The radical extension is abelian and the norm index formula gives finite
index of the character kernel. Thus `kpTameLeviRelativeUnit` combines the
comparisons. For even $n$, tameness makes $2$ a unit and all block
determinants are units, so `kpStarSign_levi_of_unit` identifies the product
of the signs with the ambient sign. For odd $n$ the multipliers are all one.
Finally `kpRelativeUnitConjugation` transports the comparison back. The
character on $\det t$ is trivial, and both Weyl factors and the star sign
are invariant under conjugation.
