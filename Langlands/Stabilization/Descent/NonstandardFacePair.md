# The common action and the coefficient of two Levi faces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.3–5, pp. 925–930, use corresponding Levi subgroups of a
nonstandard triple and the coefficient of vol. 1, III.6.4. The comparison
on pp. 929–930 uses the action on the two ambient root data as well as
the relative split spaces. `NonstandardFacePairStatement` derives the
finite action and the coroot data for that comparison.

Let $U$ be a nonstandard triple on pinned groups $C,D$ over a field of
characteristic zero. Take standard Levi faces $X,Y$ with their based
derived covers. A `FaceAction` is a common action through a surjection
from the absolute Galois group to a finite group with open kernel. Such
an action exists. For **each** such action $P$, if the signed root sets
correspond under $\tau_U$, there is a `LeviFace.Pair` $Z$. This is a
`LeviPair` for $P$ whose root subsets are exactly the images of the
two specified face embeddings.

Every such $Z$ satisfies `StandardCorootPair` and admits a simple
coroot matching with finite orbit labels. For any matching $q$ with a
finite enumeration of those labels, the following hold.

* On simple indices $i$ of $C$ the match is $\tau_U^{-1}(i)$ and the
  scale at its orbit is $b_U(\tau_U^{-1}(i))$.
* The chosen Levi orbits omit at least one orbit exactly when $X$ is
  proper, meaning its defining cocharacter is nonzero on some simple root.
* A positive common denominator for the scales exists. For every
  clearing $N$ the fixed dual centre coefficient
  $n^{-a_{M_2}}|\ker\widehat j_n|$ in `matchedCenter q` equals the
  rational fixed-lattice coefficient `P.ρ.coefficient Z.M`.

These are statements about roots, coroots and indices. The measure
comparison and pushforward of unipotent distributions require further
data as in `NonstandardCoverStatement`.
