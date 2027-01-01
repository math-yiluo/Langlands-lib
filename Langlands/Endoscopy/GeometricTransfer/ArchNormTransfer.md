# Transposition over finite unions of geometric classes

This is the archimedean support argument for one norm datum in the
direction of Mœglin–Waldspurger, vol. 1, I.5.7, using the localization
of I.5.2. It treats geometric conjugacy in one twisted space. In
particular it does not establish the finer real stable support condition
(st1) or simultaneous transfer on a real K-space.

Let $p_i$ run over a finite family of geometric source points with closed
twisted orbits. Write $O_i$ for the rational semisimple points geometrically
conjugate to $p_i$ and $U_i$ for the rational semisimple points of the
endoscopic group related to $p_i$ by the norm chart. Take connected
reductive source and endoscopic groups with twists of finite geometric
outer order. Assume `OrbitRepresentatives` for the geometric class of
each rational semisimple source point, including the required
representatives for unipotents in its centralizer.

`GeometricNorm.comp_mem` proves that composing a continuous stable
functional with continuous matching transfer sends support over
$\bigcup_i U_i$ to geometric support over $\bigcup_i O_i$. On the stable
side support is tested after pullback to the auxiliary space. On the
source side the result includes support in finitely many rational
twisted conjugacy classes. Both support conditions use the semisimple
part, so singular elements are included. The hypotheses include density
of the matching rows and continuity of stable orbital integrals of each
auxiliary test on the regular locus.

The proof applies `ArchNormParameters` to get a single parameter system
for all indices. The general lemma `Parameters.comp_mem_iUnion` takes
the finite range of the source values and the union of the finite
target images. The norm sends the latter into the former by the
classwise mapping property. Membership on semisimple points follows by
taking the existential quantifier over the individual fiber descriptions.
For a nonempty family this gives the hypotheses of `transferOver`, using
the common Jordan parameters from any index. For the empty family the
stable functional vanishes. No disjointness is required.

For finite-dimensional Lie charts, with the auxiliary structure morphism
affine, assume the orbital data and convergence hypotheses of
`ArchContinuousTransfer`, `SameRoots` for the chosen representatives, and
existence of a raw match for each source test. `transpose` specializes
the preceding argument to the resulting continuous transfer $L$.
`transferGeom` includes the dual Haar lines of the endoscopic and source
groups. `transferGeom_pairing` evaluates against an arbitrary source test
tensored with its measure line. In Haar coordinates the two sides are
$(d\circ L)(f)$ and $d(Lf)$, by the coordinate identities for
`withDualMes` and `withMes`.
