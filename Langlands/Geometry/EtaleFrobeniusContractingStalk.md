# The contracting stalk of the realized Frobenius correspondence

Varshavsky's restriction to a closed invariant subscheme uses the
exceptional base-change mate to restrict the coefficient map. At a reduced
point fibre, the target of that mate is the ordinary stalk after applying
the identity comparison for exceptional pullback. See Varshavsky,
*Lefschetz–Verdier trace formula and a generalization of a theorem of
Fujiwara*, §1.1.9 and §2.1, [arXiv:math/0505564v2](https://arxiv.org/abs/math/0505564v2).

`EtaleFibrePurityStatement` expresses the normalization of the étale purity
map on that fibre. It compares the exceptional restriction with the
composition isomorphisms of ordinary pullback after restricting the support
to an open.

`restrictedStalkMap_eq_ordinaryLocalOperator` allows any map
\(\tau:f^*M\to f^!M\) and assumes the same normalization on the chosen
point fibre for that map. The normalization replaces the exceptional tail of
the composite. Associativity of pullback composition and naturality move the
ordinary pullbacks past the two coefficient maps. The resulting formula
identifies the endomorphisms along the equality between the two
parenthesizations of the point composed with the first leg.

`restrictedTwist` assembles the coefficient map for the open restriction
from the two ordinary pullback maps and \(\tau\).
`package_restrictSupport_eq_restrictedTwist` identifies this construction
for the mate of the torsor's Galois trace with the support restriction of
`packageCorrespondenceOfPullbackMaps` by unfolding the two constructions.
