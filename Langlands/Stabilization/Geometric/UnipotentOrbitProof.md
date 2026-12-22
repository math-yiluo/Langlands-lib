# Detecting unipotent representatives by the semisimple class

`Langlands.Stabilization.Geometric.unipotentOrbit` proves
`UnipotentOrbitStatement` for the orbital subset of the distribution basis.
The argument compares representatives place by place before passing to their
orbits modulo the common torus.

## Jordan components

`Component.Unipotent.conj` applies functoriality of unipotence to the
inner automorphism. For a unipotent tuple, use
`Component.Unipotent.hasSemisimplePart_one` at each place. The closed
embeddings of the torus induce injections on rational points. On the
product of local points the proof uses `GlobalCentralTorus.embedAt_injective`
from `Descent.UnipotentOrbit`.

## Orbital labels

For a class $c$, `D.orbitalPart` gives representatives $x,s$ of the class
and its semisimple label in a common component and in the required subgroup.
By `GlobalCentralTorus.isIdentityClass_iff_mem_range`, the label lies over
the identity precisely when $s$ is in the image of the central torus.
In this case $s^{-1}x$ belongs to the subgroup and to $c$. The local
decompositions of $x$ show that it is unipotent.

Conversely, if the class contains a unipotent point, the semisimple
class contains the identity by `HasSemisimpleClass.mem_iff` in
`Descent.OrbitalSemisimple`. This gives membership in `D.Γunip`.

Finally, if $x$ is unipotent, `JordanPair.translate` gives the image
of $z$ as the semisimple part of $z h x h^{-1}$. If this point is
unipotent too, `JordanPair.unique` identifies the image of $z$ with
$1$. Injectivity forces $z=1$. Conversely, conjugation alone preserves
unipotence.
