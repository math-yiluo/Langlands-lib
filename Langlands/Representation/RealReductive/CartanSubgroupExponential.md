# The exponential on a Cartan subgroup

For a real reductive group with connected real points and a Cartan subalgebra
`𝔥`, `cartanZeroExpToSubgroup` views the exponential on `𝔥 ∩ ⁰𝔤` as a map
into the Cartan subgroup `H` of `⁰G`. The theorem
`range_cartanZeroExpToSubgroup` identifies its range with the connected
component of the identity in `H`.

The proof identifies `𝔥 ∩ ⁰𝔤` with the subspace that
`isAbelianLieSubgroup_cartanRange` assigns to the linear realization of `H`.
The exponential sends addition to multiplication on this subspace because
its elements commute in the ambient algebra. Its image is therefore a
subgroup. The local exponential description from
`isAbelianLieSubgroup_cartanRange` gives an identity neighbourhood in that
image, so the image is open and closed. It contains the identity component.
The image is connected because the Cartan subspace is connected and the
exponential is continuous. This gives the reverse inclusion.

The last corollary gives surjectivity onto `H` when `H` is connected.
