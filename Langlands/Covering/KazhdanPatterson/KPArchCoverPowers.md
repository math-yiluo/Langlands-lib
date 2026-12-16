# Normalized powers on the purely archimedean cover

For a totally complex number field, `KPArchRadial.archCoverPower` takes the
`kpArchTensor` of the local `ComplexPlace.coverPower` tests. It uses a single
Haar measure on the common complex matrix model and allows the radius to
vary with the place. The coefficient character on the tensor is the inverse
of the one supplied in the trace data. By the local coefficient identity,
pullback along `kpArchAssembly` recovers precisely the product of the local
tests, as asserted by `archCoverPower_assembly`.

`isProperMap_kpArchAssembly` applies more generally to finite coefficient
groups, with open lifted levels outside a finite set and local homeomorphisms
as projections. The assembly map is an open continuous surjection. Each
kernel element has trivial matrix coordinate at every infinite place, so
it belongs to the image of the finite product of coefficient groups. The
finite kernel implies properness.

`archCoverPower_scaled` equips the purely archimedean subgroup with the
induced adelic topology. For any Haar measure $m$ there, a single $b>0$
works for every choice of radii $R$. The first test is continuous, compactly
supported and self-adjoint under inversion and conjugation. Its $(j+1)$-fold
convolution with respect to $m$ equals $b^j$ times the assembled test at
index $j$. The proof chooses local Haar measures and applies
`exists_scaled_tensor` to the local scales from `ComplexPlace.coverPower_scaled`.
The quotient measure factor and the local scales are all independent of $R$.
