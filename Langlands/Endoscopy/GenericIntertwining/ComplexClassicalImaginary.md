# Imaginary twists on complex classical inducing data

## Normalization and torus data

`imaginaryData t` specializes `Langlands.Archimedean.characterOfParams` to
weight zero and exponent $it$ for real $t$. By `character_eq_complexNorm` its
value at $z\in W_{\mathbb C}=\mathbb C^\times$ is
$$
  |z|_{\mathbb C}^{it}=(z\bar z)^{it}=\lVert z\rVert^{2it}.
$$
`imaginaryData_apply` proves the normalized formula with `complexNorm`.
`imaginaryData_zero` gives the trivial character and `isUnitary_imaginaryData`
uses the vanishing real part of the exponent.

`imaginaryTwist d t` multiplies the $j$th torus character in $d$ by this
character for $t_j$. Its weight is unchanged, its exponent becomes $s_j+it_j$
and the new tuple is unitary if the input is. These assertions follow by
unfolding `ComplexCharacterData.mul` and using multiplicativity of norms.
`bcExponent_imaginaryTwist` and `evenExponent_imaginaryTwist` expand the sum
in the Borel exponent and distribute multiplication over addition. Thus on
the real split part the shift is $H\mapsto\sum_j 2it_j H_{jj}$.

## Shifts constant on Levi blocks

For a system of cuts $c$, `blockTimes c t` assigns $t_k$ to every coordinate
of the $k$th general linear block and zero to each residual coordinate.
`blockTimes_blockCoord` uses the inverse relationship of `cellOf` and
`blockCoord`. `residualCharacter_imaginaryTwist` and
`blockCharacter_imaginaryTwist` compute the restrictions. The residual tuple
is unchanged, and on a block the extra factor of the inducing character is
$$
 \prod_j |x_j|_{\mathbb C}^{it_k}
 = \left|\prod_j x_j\right|_{\mathbb C}^{it_k}
 = |\det(\operatorname{diag}(x))|_{\mathbb C}^{it_k}.
$$
`block_torusProduct_imaginaryTwist` proves the product identity by mapping a
product through a character. On the Weil side `glParameter_imaginaryTwist`
checks entry by entry that the matrix of this block at $z$ is multiplied by
the scalar $|z|_{\mathbb C}^{it_k}$.

## Induction and diagonal parameters

`dualParameter_imaginaryTwist` and `evenParameter_imaginaryTwist` compute
the diagonal parameter for arbitrary torus shifts as a pointwise product of
the two diagonal parameters. In `isBCParameter_imaginaryTwist` and
`isEvenParameter_imaginaryTwist`, the product tuple gives a parameter of
the normalized induction in stages from the twisted data. The proof applies
`isBCParameter_mulData` or `isEvenParameter_mulData` to the unitary tuples,
then uses `bcCutInduction_equivalent` or `evenCutInduction_equivalent` to
transport the principal series identification. These formulas apply in the
chosen torus coordinates, including repeated characters. They concern twists
of inducing data and make no assertion that independently conjugated
representatives can be multiplied.
