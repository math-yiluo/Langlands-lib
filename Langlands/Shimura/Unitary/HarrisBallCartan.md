# Cartan decomposition on the Harris ball

For the product of unitary groups with distinguished signature \((r+1,1)\)
and definite signature at the other places, `harrisBallBoost` is the split
one-parameter subgroup. The subgroup is the exponential of
`harrisBallSplitGenerator` and acts as the identity at every other place.
At the distinguished place its first and last coordinates form a block with
\(\cosh t\) on the diagonal and \(\sinh t\) off the diagonal. The remaining
coordinates are fixed. In the Witt coordinates of `HarrisRankOneGeneration`,
the generator has diagonal entries \(1\) and \(-1\) in these two positions
and zero elsewhere.

The proof conjugates the diagonal generator by `wittBasis` and computes its
matrix exponential in the diagonal coordinates. The fractional action from
`HarrisUnitaryBall` divides the positive entries of the last column by the
last entry, giving \(\tanh(t)e_0\) as the image of the origin.

`exists_harrisCompact_smul_boost_origin` identifies the compact orbit through
each point \(z\) with the boost point at \(t=\operatorname{artanh}|z|\).
For \(z\ne0\), the proof extends \(z/|z|\) to an orthonormal basis. The
corresponding positive-block unitary matrix fixes the negative coordinate
and carries \(|z|e_0\) to \(z\). The identity handles \(z=0\).
`exists_harrisBallSection_eq_compact_mul_boost_mul_compact` uses the
origin stabilizer to factor the ball section as \(k_1 a(t) k_2\), with
both compact factors in `harrisUnitaryCompact`.
