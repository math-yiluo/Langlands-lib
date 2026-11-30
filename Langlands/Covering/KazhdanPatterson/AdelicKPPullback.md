# The determinant twist and rational descent in the adelic cover

The determinant embedding defines a homomorphism of restricted products
when it carries the chosen local linear levels into the special-linear
levels. In these coordinates, `adelicKPCocycleData` forms the product of
the local cocycles `kpPullbackCocycle`: the direct determinant pullback
of each supplied level-normalized local special-linear cocycle,
multiplied by the pairing \(H_i\) of the two determinants to the power
\(c+1\). On the levels the pairings of determinants are assumed trivial.

The construction is general: the local special-linear cocycles and the
pairings \(H_i\) are independent inputs, and nothing relates them. In
this generality the result is the determinant pullback with twist
exponent \(c+1\) and need not be an extension of the source.

Suppose the coefficient group is the group of \(n\)-th roots of unity,
each \(H_i\) is the \(n\)-th Hilbert symbol of the local field, and
each local special-linear cocycle represents the extension of
\(\mathrm{SL}_{r+1}\) attached to that symbol. Then at each place the
local cocycle `kpPullbackCocycle` represents the extension of
\(\mathrm{GL}_r\) with Kazhdan–Patterson parameter \(c\): the direct
pullback with one appended inverse determinant has parameter \(-1\) by
the padding formula on printed p. 43 of the source cited below, so the
twist of exponent \(c+1\) gives parameter \(c\). This compares
extension classes place by place. Identifying the assembled extension
with the global extension of §0.2 needs further conditions, which are
not imposed here: the local fields are the completions of one global
field, with the common group of roots of unity identified at all
places, and at almost every place the linear level is the integral
linear group of the ring of integers and the lift on which the local
cocycle is trivial is the canonical lift of printed p. 43, as required
on printed p. 49.
Under those conditions the comparison is still one of extensions,
since normalizing the local cocycles on the levels changes the cocycle
representative.

The finite product of the local twists is the \((c+1)\)-st power of
the product of the local symbols on the two determinants. Cofinite
level membership guarantees finite support of both the special-linear
cocycle and determinant-symbol families.

`adelicKPRationalLift` starts from a homomorphic lift of the rational
diagonal after the determinant embedding. The product formula for the
two rational determinants makes the full twist trivial on that
diagonal. Keeping the coefficient of the special-linear lift therefore
gives a homomorphic lift of the linear diagonal. The lift is injective
when the diagonal map is. The local levels, the special-linear
rational lift, and the determinant-symbol product formula are inputs.

This uses the determinant embedding and twist of Kazhdan and
Patterson, *Metaplectic forms*, §0.1, printed pp. 41–43 (PDF pp. 8–10),
and their adelic construction and rational splitting in §0.2,
printed pp. 49–51 (PDF pp. 16–18).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
