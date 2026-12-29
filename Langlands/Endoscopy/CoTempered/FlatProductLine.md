# Flat tests on a product Levi

The comparisons for block permutations and inner reflections use
`ProductLevi.FirstLine` and `ProductLevi.SecondLine`, respectively.
`FlatProductLineStatement` gives the two `regular` clauses by testing
the inner operator on flat families and the corresponding factor operator
on extensions of individual sections. It concerns the regularity clauses
alone. The Weyl integrals and their quotient measures enter separately.

Fix an identification $\theta:L\to H_1\times H_2$ and a subgroup $H$ of
$L$. Assume `InnerFlatTests` for the operator $J_z$ inside $L$. In each
comparison choose source product identifications $X_z$ whose inverse
maps on the inducing carriers are independent of $z$. The two parabolic
quotients in $H_1$ and $H_2$ are compact.

When the first factor varies, let $K_1$ contain the first projection of
$\theta(H)$. For the operator $J_{1,z}$, `FactorFlatTests` requires that
each section at zero extend to a family constant on $K_1$ on which all
output coefficients are meromorphic on $\Omega$ and continuous at zero.
For any fixed section on the second factor, that extension works at once
for the inner coefficients of the resulting pure tensor and for the
first factor coefficients. The second conclusion has the same content
when the first factor is fixed and the second varies, using the second
projection and $K_2$.

The assertions follow from evaluation of the tensor product of induced
sections and the independence of the carrier identifications.
