# The regular orbit in a twisted affine Springer fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3,
Lemma 3.3.1, p. 42, identifies the regular locus of the affine Springer
fibre as a principal homogeneous space under the local Picard action.
Choosing the Kostant section gives a distinguished integral model, so one
can state the result with a trivialization.

`RegularSpringerOrbit q a` expresses this property for the symmetry `q`
of a section and a parameter `a` over the disc with ring `R⟦t⟧`.
It asks for a natural isomorphism from the underlying functor of the
local Picard group to the regular subfunctor. After inclusion into the
whole Springer fibre, the isomorphism carries multiplication to the
given action. On each test algebra the regular locus is nonempty and
each ordered pair of regular points determines a unique translation.

`TwistedSpringerOrbitStatement` specializes this assertion to a descended
Kostant pair `K` in good characteristic with its symmetry
`SectionSymmetry.ofKostant K hg`. It allows every integral parameter over
every disc mapping to the base of the twist. This functorial form of the
torsor assertion uses regularity of the reference section and requires
no regular semisimplicity condition on the generic parameter. Openness
and representability are separate geometric assertions.
