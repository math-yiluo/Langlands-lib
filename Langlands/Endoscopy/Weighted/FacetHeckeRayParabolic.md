# A compactness criterion for a cocharacter parabolic

This auxiliary argument converts control of conjugation along a ray into
membership in a parabolic. Let `χ` be a cocharacter of an affine group over
a Hausdorff topological field and let the powers of a unit `t` tend to zero.
If the conjugates of `x` by the nonnegative powers of `χ(t)` belong to a
compact set, then `x` is in the dynamic parabolic of `χ`.

For a Laurent polynomial with a negative power, let `-d` be the least
degree in its support. Multiplying by `T^d` gives a polynomial `p` whose
constant term is nonzero. If the values of the original Laurent polynomial
along units approaching zero lie in a compact set `S`, the closed set
of pairs `(z,y)` satisfying `p(z) = y z^d` in the product of the field
with `S` has closed projection to the field. The projection would contain
zero, contradicting `p(0) ≠ 0`.

Apply this observation to each coordinate of the conjugation orbit.
By `pointRing_conj`, its Laurent polynomial comes from evaluating the
coaction coefficients at `x`. Its values at the powers of `t` belong to
the continuous image of the given compact set. Vanishing of all negative
coefficients is precisely `mem_parabolicPoints_iff`.
