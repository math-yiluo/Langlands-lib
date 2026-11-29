# The determinant twist and rational descent in the adelic cover

The determinant embedding defines a homomorphism of restricted products
when it carries the chosen local linear levels into the special-linear
levels. In these coordinates, `adelicKPCocycleData` forms the product of
the local determinant-twisted pullback cocycles. On the levels the
determinant symbols are assumed trivial.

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
printed pp. 49–50 (PDF pp. 16–17).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
