# Proof of the rational residual comparison

`orderedRational` proves `OrderedRationalStatement` for the unshifted
Levi tests of `OrderedProduct.Matches`. This is an internal step in
applying the paired Levi normalization of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets*, arXiv:2410.13504v3, §1.10, pp. 30–31. The inputs are the
rational orbital comparison `OrderedOrbitalStatement`, the product
chart and support on the two target identity components.

## Representatives on the slices

For an even orthogonal residual group, multiply a source slice by the
indicator of the component indexed by the parameter determinant. This
preserves local constancy because the identity subgroup is open and
closed, and the support only shrinks. The chart supplies a rational
representative of the restricted test. Each source point lies in the
specified component. Conjugation by an element of the identity subgroup
preserves membership in that subgroup in both directions. Passing to
representatives of the orbit quotient therefore gives equality of the
restricted and unrestricted orbit functions everywhere. The same
rational test works for the original slice. In all other cases the
source support condition is automatic.

Every target slice has connected support in the sense of
`OrderedResidual.Connected`, by testing the original support at the
fixed GL coordinate and the given residual point. The embedding clause
of the chart supplies a rational representative after transport to the
table keys. Choose the representatives independently on both sides.

## Comparing functions on the GL products

Fix any representatives satisfying `Slices` and any rational row. Write
$c$ for its nonzero chart scale. Pull back the partial applications of
the two residual distributions along the two GL charts, obtaining
Schwartz–Bruhat functions $A$ and $E$. Apply `OrderedOrbitalStatement`
to each source slice paired with the target slice at the identity, then
to each target slice paired with the source slice at the identity.
The resulting equalities identify $A$ with $c$ times the raw transfer
sum and $E$ with $c$ times the stable orbital integral. Multiplication
by $c^{-1}$ gives the required `RawTests`. Conversely all such tests
$f,g$ satisfy $A=cf$ and $E=cg$ pointwise.

The product orbital sum is homogeneous by
`Tempered.CycleFactorTransfer.twistedOrbitFunction_smul`, scalar
multiplication under the integral, and distributivity over the finite
sum of representatives. Substitution of the two function equalities
therefore allows cancellation of $c$ while retaining `LeviIndex.ratio`
on the source side. Surjectivity of the chart on ordered rows gives the
reverse implication for every row of `OrderedProduct.Matches`.
