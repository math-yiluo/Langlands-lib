# Restricting a bounded test to one place

`sliceBounds` takes the compact preimage defining `sliceCompact` under the
closed embedding of the local group. Choose a lift from each such subgroup
to the global infinite compact. Precomposition with this lift maps the given
finite-dimensional coefficient space linearly to a finite-dimensional space
of local coefficients. At a finite place pull the global open level back along
the one-place map followed by finite projection.

To verify the bounds, take a point $g$ where the test is nonzero. The Haar
scalar is positive, so the coordinates of $g$ satisfy the outside unit
condition and the product of all displayed factors is nonzero. For a
displayed place $i$, delete that factor from the product, leaving a nonzero
scalar $r$. Replace the $i$-coordinate of $g$ by $x$ by multiplying the
one-place inclusion of $x$ by `awayPart` of $g$. Separation shows that the
local factor at $x$ equals the value of the global test there multiplied by
the Haar scalar divided by $r$.

This restriction is continuous. Triviality of the central subgroup turns the
global support condition into a compact bound, whose translate and projection
bound the local support. Left translating the one-place variable at infinity
now uses precisely the chosen lift and the left coefficient condition. At a
finite place the one-place inclusion has trivial infinite components, so
reinserting its finite projection recovers it and the global left level
condition applies.
