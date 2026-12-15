# Signed moments on a common outside fibre

The comparison of discrete spectra calls for one index set for all tests,
even when a label projection kills some of the terms. The following is an
internal reformulation of `KPDiscreteLineMomentStatement` for this purpose.

`KPDiscreteWordSum z a t` requires unconditional convergence to $t(l)$ of
the mixed words evaluated at the systems $z_i$, weighted by $a_i$. On the
support of $a$ the pairs are Hermitian and their traces are uniformly bounded
at each place. `KPDiscreteWordFibre z a y i` requires an injection $i$ whose
image, on that support, consists precisely of the systems having the trace
and determinant of $y$ everywhere. Off the support there is no condition on
the systems or on membership in the image.

`KPSignedPacketMomentStatement` takes two such expansions over a nonempty
set of places and a Hermitian reference system $y$. Assume the first word
sum minus the second is a `LineTrace`. For any two injections selecting
the fibres, the weights pulled back to their disjoint union, with a minus
sign on the second, satisfy `KPDiscreteHeckeMoment`. This follows by
using $y$ itself for the zero terms in the selected sets and retaining
only nonzero terms outside those sets as auxiliary indices. The existence
of the two trace expansions and their comparison are hypotheses.
