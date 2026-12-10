# The center projection for a real parabolic

The regular vector of the split component is fixed by the positive
involution, so its real adjoint endomorphism is diagonalizable with real
eigenvalues. The complexifications of those eigenspaces span the complex
Lie algebra. Independence of eigenspaces rules out additional eigenvalues.

The positive restricted root spaces lie in the positive eigenspaces at
the regular vector. The reverse containment is the positive-eigenspace
criterion for the nilradical. Extension of scalars therefore identifies
the complex nilradical with the span of the positive vectors in any
eigenbasis at this vector.

`ParabolicPair.exists_centerProjection` applies the real-weight PBW
projection to the complexified Levi inclusion, whose image is the
zero eigenspace. The resulting congruence modulo the right ideal of the
nilradical is the one used by Knapp, *Representation Theory of Semisimple
Groups* (1986), Proposition 8.22 and (8.34), printed p. 225.
