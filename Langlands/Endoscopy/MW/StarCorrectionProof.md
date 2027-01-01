# Realizing the pinned star action by corrected descent

`starCorrection` proves `StarCorrectionStatement`. Write $D$ for scalar
descent and $S$ for the semilinear pinned lift of the star action. The
composite $S \circ D^{-1}$ preserves the chosen torus by naturality of
descent and the defining square of the pinning isomorphism. Its action on
characters is the Weyl element taking the ordinary Galois action to the
star action. To see this, write each character as a Galois translate,
then use the character formula for the semilinear pinned lift.

The Weyl criterion for inner automorphisms gives a point of the adjoint
quotient. Over the algebraically closed field the resulting locally inner
automorphism is conjugation by a group point $v$. Thus
$S = \operatorname{Int}(v) \circ D$.

On sections, base change followed by $D$ gives ordinary Galois conjugation.
The displayed factorization therefore realizes `IsCorrection` with the
same $v$. Base change of sections commutes with the torus inclusion, so the
pinning square gives the claimed identity on torus points as well.
