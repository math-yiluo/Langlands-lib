# Affine base change of fine ordinary moduli

`AffineFineModuli` records a fine moduli scheme of polarized abelian
schemes of dimension `g`, polarization degree `d²`, and ordered full
level `m`, over an affine base. It supplies a quasi-compact structure
morphism, an immersion into a finite projective space over the base,
and a universal datum whose pullback classifies locally Noetherian
test schemes.

`affineFineModuliOfRepresentation` starts with a fine representative
over `Spec ℤ[1/m]` and a ring map from `ℤ[1/m]` to the new base ring.
The Cartesian square identifies maps to the pulled-back scheme with
maps to the original representative. The canonical maps to
`Spec ℤ[1/m]` agree by uniqueness. The representing isomorphism sends
the identity to the universal class, and naturality identifies every
classified datum with the corresponding pullback of that class.
The projective-space immersion and quasi-compactness survive base
change.

`exists_affineFineModuli` applies this construction to the eventual
ordinary representability statement following Mumford, Fogarty and
Kirwan, *Geometric Invariant Theory*, Theorem 7.9.
