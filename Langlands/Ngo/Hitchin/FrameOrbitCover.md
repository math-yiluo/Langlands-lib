# An étale orbit cover of the framed Picard group

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.5.5–4.5.7
(pp. 62–63), relates automorphisms of torsors to sections and describes
change of rigidification. The construction here isolates a scheme cover
useful for the Deligne–Mumford assertion in Proposition 4.5.5.

For a homomorphism $f:G\to H$ of group schemes over a scheme $B$, take a
lift $i:U\to G$ of an étale surjection $U\to H$ and an étale surjection
$q:V\to\ker f$. The map `Framing.orbitMap` in this case sends $(u,v)$ to
$i(u)q(v)$, using the inclusion of the kernel. It factors through
$U\times_B\ker f$. The first arrow is a base change of $q$. The kernel
pair description of $G\times_H G$ identifies the second with the base
change of $U\to H$ along $f$. Thus the orbit map is étale and surjective.
When $f$ is smooth and surjective, étale local sections supply $i$.

`RigidifiedRepresentation.frameOrbit` takes the acting group to be the
marked fibre and uses change of frame. Over an algebraically closed
parameter field, `exists_frameOrbit_cover` assumes smooth affine
coefficients, representations of the framed and unframed Picard functors,
and `HasLocallyConstantSections`. The projection geometry gives smoothness
of the forgetful homomorphism and étaleness of the map from the marked
fibre to its kernel. The latter map is locally surjective for the étale
topology. For the forgetful homomorphism, fppf local lifts reduce
surjectivity to surjectivity of the kernel over the field, which follows
from the identity section. Applying the preceding construction produces
an étale surjection onto the framed group.
