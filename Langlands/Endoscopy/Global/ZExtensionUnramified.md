# Unramified places of a z-extension

Fix a number field $F$, a z-extension $1 \to Z \to H \to G \to 1$ and a
finite place $v$. The definition `ZExtensionUnramifiedStatement` in
`Langlands.Endoscopy.Global` states that $H_{F_v}$ is unramified if and only
if $G_{F_v}$ and $Z_{F_v}$ are both unramified. The extension includes the
connected reductivity of $H$ and $G$ and the inducedness of $Z$.

The predicate `IsUnramifiedGroup v` requires a geometric Borel defined over
$F_v$ in a connected reductive group and a split maximal torus after further
extension to the inertia fixed field. The equivalence is a consequence of
Borel and maximal torus correspondence. A split maximal torus maps onto a
split maximal torus and contains the central kernel, which therefore splits.
Conversely, the preimage of a split maximal torus is split if the kernel
splits, by `CentralExtensionHopfSpec.isSplitTorus_of_split`. The result
applies to the source of `AuxiliaryFibreProduct.fibre` and deals solely
with the given field groups.
