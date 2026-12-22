# Galleries of positive systems

`RootArrangement` records a finite set of vectors in a real vector space, closed under negation and reduced on real lines. `Chamber` means the set of roots positive for some real linear functional nonzero on every root. `Wall S a` requires a functional vanishing at `a` and strictly positive on the rest of `S`. For a positive root `a` on such a wall, `Chamber.cross` proves that replacing it by its negative produces another chamber. The lexicographic construction `chamber_lex` works by adding a sufficiently small positive multiple of the second functional to the first.

`Chamber.gallery` transports a property from one chamber to another by these crossings. Every intermediate chamber contains the intersection of the endpoints and lies in their union. Each crossed root belongs to the starting chamber and is absent from the target.

To find a wall, fix a target functional $q$ and perturb the starting functional $p$ within its chamber so that the ratios $q(a)/p(a)$ are pairwise distinct on the positive roots. For unequal positive roots $a,b$, reducedness implies that $q(b)a-q(a)b$ is nonzero. A linear form avoiding the finitely many corresponding hyperplanes gives a perturbation direction. For different chambers the minimum ratio $m$ is negative, and $q-mp$ gives a wall at its unique minimizer. Crossing decreases the number of remaining positive roots outside the target, which proves the induction principle.

This is an internal finite arrangement argument for reducing changes of polarization to one root at a time. It uses no reflection group hypothesis.
