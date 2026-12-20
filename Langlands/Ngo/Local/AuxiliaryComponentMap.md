# The auxiliary component map in cameral coordinates

`Langlands.Ngo.Local.AuxiliaryComponentMapStatement` makes explicit the
compatibility used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§3.9.6, pp. 52–53, when passing from the geometric image to the image of a
map of cocharacter coinvariants.

Let \(i:N\to G\) be a morphism of smooth affine commutative group schemes
over \(K[[t]]\), with \(K\) algebraically closed. The intended morphism is
\(J^0\to J\to J_1\). Give the geometric framed torsor groups the topologies
from their Grassmannian presentations, with separately continuous
multiplication. The continuous homomorphism \(p\) is required to agree
pointwise with extension of structure group along \(i\).

Assume the two component groups have the cameral identifications of §3.9.4
for a based datum \(D\) and its auxiliary datum, with common finite
splitting field and compatible Weyl actions. More precisely, assume
`HasCameralClass` for every loop under the given equivalences and branch
evaluations, and the existence of a tame coordinate, primitive root and
inertia element acting as the corresponding generator. The evaluations of
the image loop must be obtained by restricting auxiliary characters to the
original torus. These are hypotheses on the coordinates and the generic
map. The statement does not construct the central extension.

Then the component map of \(p\) in those coordinates is `coinvariantMap D π`,
induced by the cocharacter inclusion. In particular a target component lies
in the geometric image exactly when its class lies in the lattice image.
