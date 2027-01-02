# Conjugacy into the pinned dual chamber

`Langlands.Endoscopy.MW.dualDominant` proves `DualDominantStatement`.

For a pinned complex group take a regular dominant cocharacter of the
pinned maximal torus using the sum of the positive coroots. The standard
parabolic classification conjugates the given cocharacter into this torus
with its parabolic containing the one for the regular cocharacter.
The sign criterion for parabolic inclusion then gives nonnegative
pairings with all simple roots.

Suppose conjugation by $g$ carries one dominant cocharacter to another.
Apply `diagramPinnedAlignment` to that inner automorphism, with the same
pinning on source and target. The identity is a pinned correction, as one
sees by using $g^{-1}$. By uniqueness the corrected map is the identity.
The correcting element centralizes the first cocharacter, so conjugation
by $g$ already fixes it. Cancel the torus embedding.

For the complex dual the Chevalley lattice equivalence turns these
pairings into the original simple coroot evaluations. The pinned action
on a cocharacter corresponds to the weight action on $X$. This follows
by pairing with every dual character and using the inverse transpose
formula for the dual based automorphism. The weight action permutes
simple coroot inequalities, so uniqueness gives the fixed vector whenever
the conjugacy class is fixed. The reverse implication follows by applying
the automorphism to the conjugacy with this representative.
