# Values of a kernel-invariant meromorphic restriction

Let \(f\) be meromorphic with open dense holomorphic domain \(D\). Suppose that for each
translation by a vector in the kernel of a complex linear functional \(\ell\), \(f\) is invariant
on the common holomorphic domain inside some nonempty open patch. If \(\ell(v)=1\), then for
every \(\nu\in D\), the normal-form restriction along \(z\mapsto zv\) is holomorphic at
\(\ell(\nu)\) and has value \(f(\nu)\) there.

`normalFormLineRestriction_eq_of_mem` sets \(u=\nu-\ell(\nu)v\), which lies in \(\ker\ell\).
The scalar meromorphic identity theorem extends the equality for translation by \(u\) to the
common holomorphic domain. Near \(\ell(\nu)v\) the translated function is holomorphic, and
`analyticAt_normalFormLineRestriction_of_local_eqOn` identifies it with the restriction there.

`tendsto_mul_normalFormLineRestriction_of_tendsto` transfers a limit on \(D\) to the
punctured line after multiplication by a scalar meromorphic factor in \(\ell(\nu)\).
A bound on the distance to the proposed limit holds near \(z_0v\) on \(D\). At nearby
punctured parameters the restricted product is holomorphic, so the distance bound
extends by continuity from \(D\) to the points of the line.

`subset_closure_image_inter_preimage_of_dense` gives density of the image of the portion of a
dense set over an open set under a continuous surjection. A lift of any point of the open set is in
the closure of the dense set intersected with the inverse image of the open set. Continuity
then sends the lift into the closure of the image. For a nonzero complex linear functional,
this gives density of the parameters obtained by projecting admissible points in a region
defined by the projected parameter.
