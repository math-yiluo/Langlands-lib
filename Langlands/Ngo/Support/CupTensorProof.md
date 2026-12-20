# Changing basis in the external cup product

`Langlands.Ngo.Support.cupTensor` proves [CupTensorStatement](CupTensor.md).
Write $F=\overline{\mathbf Q}_\ell$ and $H(T)$ for `cupRing ℓ T`.
For the product $Z=X\times_K Y$ with $X$ proper, the proof uses the
homogeneous family from [cupKunneth](CupKunnethProof.md) to establish
bijectivity of a linear map defined independently of any basis. This
allows the final expansion to use a basis that mixes degrees.

## Coordinates on the tensor product

Let $A$ be an $F$-algebra and $B$ an $F$-vector space. Suppose $I$ is
finite and $b:I\to A$ gives a bijective coordinate map
$a:F^I\to A$, $c\mapsto\sum_i c_i\cdot b_i$. This map is linear.
`CupTensor.tensorSum` constructs a linear equivalence

$$
 B^I \simeq B\otimes_F F^I \simeq F^I\otimes_F B
 \xrightarrow{a\otimes 1} A\otimes_F B.
$$

The inverse of `TensorProduct.piScalarRight` sends the tuple supported
at $i$ with value $y_i$ to $y_i\otimes e_i$, where $e_i$ is the standard
coordinate vector. Interchanging tensor factors and using $a(e_i)=b_i$
gives $b_i\otimes y_i$. Summing these single-coordinate tuples shows
that the equivalence is $T_b(y)=\sum_i b_i\otimes y_i$.

## The ordered external product

Now take $F$-algebras $A,B,C$ and algebra maps $P:A\to C$ and $Q:B\to C$.
Bilinearity gives the linear map `CupTensor.external` with
$E(x\otimes y)=P(x)Q(y)$. Its composite with $T_b$ is

$$
 (E\circ T_b)(y)=\sum_i P(b_i)Q(y_i).
$$

Since $T_b$ is bijective, this expansion is bijective exactly when $E$
is bijective (`CupTensor.external_iff`). Only scalars need to commute
with arbitrary elements. The formula keeps $P(b_i)$ to the left of $Q(y_i)$.

Apply this calculation to $H(X),H(Y),H(Z)$. By the three specified
scalar map equalities and [cupScalar_properties](CupScalarProof.md),
the pullbacks $p^*,q^*$ respect scalars, giving the algebra maps $P,Q$.
For the distinguished family from `cupKunneth`, the scalar expansion
on $X$ and the product expansion on $Z$ are both bijective. Centrality
gives $b_i\,\mathrm{cupScalar}_X(c_i)=c_i\cdot b_i$, so the first
expansion supplies precisely the coordinate map used above.
`CupTensor.bijective_external` now gives bijectivity of $E$ from the
second expansion. `LinearEquiv.ofBijective` retains its formula on pure
tensors. Finally, for any finite basis $b$ of $H(X)$, the inverse of
`b.equivFun` supplies its coordinate map. `CupTensor.arbitraryBasis`
applies the same equivalence of bijectivity in the other direction,
giving existence and uniqueness of the right coefficients in $H(Y)$.
