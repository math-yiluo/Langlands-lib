# Integral embedding and Haar normalization for cyclic induction

`CyclicInductionNormalizationStatement` concerns restriction of scalars
`GL_m(E) → GL_{md}(F)` for an extension of finite `p`-adic fields, at
independent field universes. The embedding is closed for the actual
local-field topologies. If the chosen basis identifies the integer
ring of `E` with the product of `d` copies of the integer ring of `F`,
the integral subgroup of `GL_m(E)` is the preimage of the integral
subgroup of `GL_{md}(F)`.

For integrality, each block of the restricted matrix is a multiplication
matrix in the given basis. When the scalar is integral, multiplying the
basis elements by it yields integral elements, so the columns are integral.
Conversely, an integral multiplication matrix sends the integral coordinate
vector of `1` to an integral vector, whose corresponding element is the
scalar. Applying this comparison to a matrix and its inverse gives the
integral subgroup equality. For the topology, the injective matrix map
has an `F`-linear left inverse. Both maps are continuous in the actual
finite-dimensional module topologies. This gives a closed embedding on
matrices and therefore on their unit groups.

`restrictionCentralizerContinuousMulEquiv` uses the common-centralizer
identity and the induced topology of the scalar restriction embedding.
It endows the algebraic centralizer isomorphism with continuity in both
directions. `centralizerHaar_eq_map_restriction` identifies two measures
on the centralizers whenever their images agree in the ambient group.
This follows from injectivity of pushforward under the closed inclusion
of the ambient centralizer. `sphericalHaar_map_reindex_volume_one`
checks the spherical Haar normalization after renaming matrix coordinates.

`kappaMatchAt_of_compatible_pair` transports one matching identity to
arbitrary compatible measures. Uniqueness of Haar measure rescales the
two centralizer measures by the same positive constant, since both
pairs agree under the centralizer isomorphism. The quotient measures
rescale inversely, so the two orbital integrals scale by a common
factor and the matching equality persists.

These comparisons give the integral embedding and the measure conventions
of Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires* (1991), I.2 and II.1–II.2, pp. 853 and 856–857, and Henniart–Herb,
*Automorphic induction for GL(n)* (1995), §7.8, pp. 169–170.
