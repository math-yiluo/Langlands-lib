# Analytic Levi-stabilized Jacquet functionals

The analytic family `balancedShahidiJacquetAnalytic` extends the compact open-cell
integral at each parameter. Applying
`twoBlockJacquetStabilizes_of_agreesWithCell` to the two determinant twists
identifies that extension with the Levi-stabilized integral. The resulting
functional therefore retains entire evaluations on flat sections and a flat
section with value one at every parameter.

On the swapped side the rank reindexing sends the maximal compact subgroup
to the maximal compact subgroup. It therefore takes a flat target family
at \(s\) to a flat source family at \(-s\) with the factors reversed. This
preserves entire evaluations. The reversed functional gives the swapped
integral by the pointwise integrand identity. Uniqueness of the stabilized
value identifies it with the nonzero Whittaker functional supplied by
`leviShahidiJacquetStabilization`.
