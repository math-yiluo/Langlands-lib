# Smooth sections along a normal subgroup

`KPSectionRealization.smoothAlong N ρ` is the subrepresentation of a complex representation of a topological group $G$ consisting of the vectors fixed by some open subgroup of the normal subgroup $N$. Conjugation by $g^{-1}$ on $N$ pulls an open stabilizing subgroup back to one for the translate by $g$. The same stabilizers witness smoothness of this subrepresentation restricted to $N$.

`dense_smoothAlong_coind` applies to a locally compact second countable Hausdorff $G$ and a locally compact totally disconnected normal subgroup $N$. Take continuous coinduction from a subgroup $P$ acting by a continuous representation on a complex Banach space. Then the vectors smooth along $N$ are dense in the compact-open topology.

Indeed, near the identity in $N$, all right translates of a given section are uniformly close to it on the prescribed compact set. The van Dantzig theorem in `Langlands.Topology.LocallyProfiniteProof` supplies a compact open subgroup in that neighborhood. Average the section pointwise over this subgroup with Haar probability measure. Continuity follows from continuity of a parameter integral over a compact space, and continuous linearity of the inducing operators preserves left covariance. Left invariance of Haar measure gives right invariance of the averaged section. The norm estimate for the integral of the difference gives the required approximation.

This construction uses Mathlib's continuous coinduction convention and `smoothVectors`. It supplies the smooth subspace needed for evaluation on sections before passage to a Hilbert completion.
