# Unique shifts in a complex Weyl orbit

`cartanSliceFormEquiv` extends complex-valued real linear forms to complex
linear forms on the Cartan in exponential chart coordinates. It combines
extension of scalars with the slice equivalence. For a compact Cartan the
central character defined in these coordinates agrees with the compact
Cartan central character. Indeed, the half sum of the positive roots in the
slice basis is the extended half sum. The two character formulas therefore
use the same Verma parameter after subtraction of this form.

Let $D$ be finite-dimensional trace data with lowest weight $-\mu$, and let
$\lambda$ be imaginary and dominant for the specified positive system.
`FiniteDimensionalCartanTraceData.uniqueWallShift` says that at every complex
Weyl translate $w(\lambda+\mu)$ there is exactly one weight index taking
that parameter to the orbit of $\lambda$. Its destination is $w\lambda$.
This is the weight calculation used in translating to the wall in the
setting of Knapp, *Representation Theory of Semisimple Groups* (1986),
Theorem 12.26, printed pp. 460–462.

Differentiating the exponential action on the given basis at zero gives
its simultaneous Lie weights. After transport to chart coordinates this
basis allows `exists_perm_weightBasis` to permute the weights, including
multiplicities, by any element of the complex Weyl group. It thus suffices
to check the assertion at the original seed. The lowest index works by
addition. For any successful index, equality of parameter characters on
Weyl orbits and the preceding comparison give equality of the compact
Cartan central characters. The positive-root Casimir bound in
`CompactCartanTensorParameters` forces this index to be the lowest one.
