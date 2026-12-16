# Differential of the nilradical determinant on a mixed parabolic

For a theta-stable parabolic `Q`, the differential of the determinant of
`Q.nilModule` is the trace of the bracket action on the kernel of the
Levi projection. The linear equivalence `nilEquiv` identifies that kernel
with the nilradical in the ambient complex Lie algebra. Conjugating by it
identifies the differential on the Levi with the trace of `nilradicalAd`.

The differential vanishes on brackets by cyclicity of trace, hence on
each eigenspace of a bracket action with strictly positive eigenvalue.
The positive eigenspaces of the compact grading span the nilradical of
`Q`. For a real parabolic `P` in the Levi, the positive restricted root
spaces of `P` have the same property for the adjoint action of its regular
element. The two applications give `nilDifferential_nil` and
`nilDifferential_realNil`.

The Cartan involution fixes the compact grading element, so it preserves
the positive part. Its restriction `nilCartan` conjugates the bracket
action of a real split vector to its negative. Invariance of trace under
conjugation then gives `nilDifferential_split`.
