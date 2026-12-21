# Proof of regular support after split averaging

`kpRankTwoRegularSupport` proves `KPRankTwoRegularSupportStatement`.
A nonzero split average gives a positive real parameter where the
unaveraged test is nonzero. Apply this observation at a conjugate of a
rational representative of each class in the finite support.

The descent argument works at any infinite place. Suppose the $m$-th
power of a scalar times a conjugate of the rational matrix there is
regular semisimple. Move the power through the scalar and conjugation.
Multiply by the inverse scalar power and use invariance under conjugation.
The characteristic polynomial of the resulting matrix is obtained from
that of the rational $m$-th power by extension of scalars. Separability
descends along this field extension.

On the ordinary side `kpJointFullLinearTest_split` translates each
infinite component by the split scalar. Nonvanishing forces the Weyl
numerator in `kpArchRegularPullback` to be nonzero, hence every infinite
coordinate of the translated $n$-th power is regular. Apply descent
with $m=n$.

On the covering side lift the conjugator from the quotient. The
conjugated rational lift has determinant norm one by the product
formula. Multiplying it by the pure infinite lift of the split scalar
therefore gives exactly the element in the split integral. Factor this
element by `coverAssembly` into a pure infinite part and a finite part.
The hypothesis on the kernel puts the infinite part in the support of
$b$. The finite part projects to the identity at the chosen infinite
place, so descent applies with $m=1$.

Finally `kpTraceNormalizedSplit_translate` moves a coefficient
translation into the covering kernel. Its inverse character factor
comes out of the integral and commutes with the normalization.
