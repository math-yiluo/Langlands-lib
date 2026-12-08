# Levi slices of the inversion integral

`slice_inversionIntegral` compares the slice of the standard integral
at a permuted Levi element with the integral of the input slice at the
original Levi element. It uses the entry-product additive Haar measure
on the inversion coordinates.

The proof moves the permuted Levi element across the Weyl representative
and conjugates the inversion radical. The Haar factor from inverse
conjugation is precisely the ratio of the target and source inducing
characters. After cancellation the source slice is evaluated at the
original Levi element, at a base point independent of that element.
`IsIntertwiningIntegral.slice_eq_integral` applies this identity to an
operator given by the convergent integral.
