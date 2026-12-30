# One dual Levi embedding for both actions

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue I*,
I.3.1, pp. 52 and 54–55, use compatible embeddings of dual groups and
representatives preserving pinned pairs. `EquivariantDualStatement` gives a
group-scheme version on the original side of this comparison.

Fix a rational parabolic pair with twisted origin, an adapted pinning, and
pinnings $d,q$ for the ambient group and the Levi respectively. The maximal
tori and their inclusions are defined over the ground field. The chambers and
simple root vectors may be geometric. The comparison of cocharacter lattices
$u$ goes from $q$ to $d$ via the common torus of the adapted pinning.

There is a dominant dual cocharacter $x$ fixed by the Galois and twist
operators, with zero roots precisely those given by the adapted Levi face.
There is a closed embedding of the complex dual Levi onto the full scheme
centralizer of $x$, inducing $u$ on characters of the dual tori by transport
and the corresponding precomposition on complex torus points. Its differential
sends each chosen simple root vector to a chosen ambient simple root vector.
The embedding commutes with every pinned Galois action and also with the dual
twists. The Levi twist is computed using the specified origin. The dual twists
use the inverse pinned operators as in `dualSchemeTwist`.
