# Proof of finite interpolation of Casimir multipliers

`casimirMultiplierInterpolation` first realizes multiplication by `w - c` on
the transform. The profile becomes `h″ - c h`, which stays even and smooth
with the same support bound. Two integrations by parts move the derivatives
onto the exponential, where they contribute the square of the chosen square
root of `w`.

For each interpolation point `c`, iterate this operation for all the other
points. The resulting transform is zero at each of those points. Dividing by
the product of `c - y` over those points keeps the transform equal to one at
`c`. The sum of the resulting profiles lies in the prescribed interval and
has transform one at every interpolation point.
