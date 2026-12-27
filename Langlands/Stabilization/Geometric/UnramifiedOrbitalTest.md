# A normalized test on a conjugacy class at the added places

This is a preliminary step for detecting the orbital functionals of
J. Arthur, *A stable trace formula I. General expansions*, §2, p. 31.
It uses the inverse-character unit of §1, pp. 14–15.

At a finite set $W$ outside the original places, suppose the character
is trivial on bounded central elements. `exists_unit_at` constructs a
finite Hecke test with value one at any prescribed point $x$. On its
component use the unit evaluated at $yx^{-1}$. The right translation
is the identity on the other components. `rightShift_mem` proves
preservation of the Hecke space by continuity, left equivariance and
translation of the compact support bound by the inverse shift.

For a global central extension with the given central torus as kernel,
suppose the character is trivial on central elements carrying a point
into its conjugacy class. Two conjugates with the same quotient point
differ by such an element. Thus `value_on_fibre` proves equality of
the test values, even though the character may be nontrivial on
other central elements.

`oneLocus` is the image in the quotient of the points in the conjugacy
class where the test equals one. Its preimage within this conjugacy
class is exactly the locus of value one. Local constancy gives a
closed set of conjugators for this value. That set is a countable
union of compact sets, so its continuous image in the Hausdorff
quotient group is Borel. This argument makes no assertion of
openness of the image.
