# Conjugation of the compact spin group by coordinate reflections

Let $D$ be a triangular lift whose projection is a covering homomorphism with
central kernel. Let $j$ be a continuous homomorphism from the real Clifford
spin group into the same cover, projecting to the usual rotation matrix.
Write $R_i$ for the matrix reversing coordinate $i$ and $e_i$ for its
Clifford vector. For any $d$ above $R_i$ and spin element $s$,
`RealTriangularLift.spin_conjugation` gives a spin element $r$ satisfying

$$
 d j(s) = j(r)d, \qquad \mathrm{unit}(r)=e_i\,\mathrm{unit}(s)\, e_i.
$$

In particular, surjectivity of the projection gives `HasSpinReflections`,
the compatibility used in unipotent averaging.

The proof first joins every real special linear matrix to the identity.
The Steinberg presentation surjects onto the matrix group, and elements
whose projections are joined to the identity form a subgroup containing
all root generators by continuity in the root parameter. The dimension
zero case is trivial. Retracting such paths by the Iwasawa retraction
joins every rotation to the identity. Lifting a path to the rotation of
$s$ reaches $s$ up to a scalar sign.

The map `realReflectSO` conjugates rotations by $R_i$. Lift the reflected
rotation path from the identity as well. Uniqueness of lifts in the given
cover identifies the two translated paths there, while
`realSpinUnit_reflection` describes the same change in the Clifford
algebra. The remaining sign commutes with the Clifford vector and its
image under $j$ lies in the central kernel. This gives the identities for
$s$ itself, including in dimension one.
