# Finiteness and proper pullback for geometric compact supports

`geometricCompact` proves `GeometricCompactStatement`. Let $K$ be a separably
closed field of positive characteristic, let $\ell$ be a prime invertible in
$K$, and let $a_X:X\to\operatorname{Spec}K$ be separated of finite type.
Write $C_X=Ra_{X!}\mathbf 1_X$ for `compactUnit ℓ X`, with coefficients in
$\overline{\mathbf Q}_\ell$.

## The degrees that can contribute

By `nonempty_shiftDecomposition_point` in `WeilConjectures.TraceFormula.PointTrace`,
$C_X$ is a finite direct sum of shifts $\mathbf 1[d_j]$. The proof transports
this decomposition along the inclusion of bounded constructible complexes
into the ambient derived category, where `gradedHom` is defined. The functor
used in degree $i$ takes a complex $C$ to
$\operatorname{Hom}(\mathbf 1[-i],C)$. Its value on each shifted unit is
finite dimensional by `finiteDimensional_gradedHom_shiftedUnit`. Additivity
and `ShiftDecomposition.finiteDimensional_obj` give finite dimensionality
on $C_X$.

The proof chooses the finite set $\{-d_j\mid j\}$ of cohomological degrees.
If $i$ lies outside it, then $-i\ne d_j$ for every $j$.
`subsingleton_hom_shiftedUnit` gives vanishing on each summand, and
`ShiftDecomposition.subsingleton_obj` gives vanishing on $C_X$.

## Proper pullback

For a proper map $h:Y\to X$, let $u_h:Lh^*\mathbf 1_X\to\mathbf 1_Y$ be
the inverse monoidal unit comparison. The map `compactUnitMap` applies
`compactPullback` at $\mathbf 1_X$ and then $Ra_{Y!}(u_h)$.

* For the identity, `compactPullback_id_app` gives the inverse of the
  pullback identity comparison under $Ra_{X!}$. By
  `boundedConstructibleUpperStarId_hom_app_unit`, the comparison itself
  at the unit is $u_{\mathrm{id}}$. The two maps cancel, proving
  `compactUnitMap_id`.
* For $Z\xrightarrow{g}Y\xrightarrow{h}X$ with both maps proper,
  `compactPullback_comp_app` introduces the inverse of the comparison
  $L(h\circ g)^*\simeq Lg^*Lh^*$. By
  `boundedConstructibleUpperStarComp_hom_app_unit`, $u_{h\circ g}$ is
  this comparison followed by $Lg^*(u_h)$ and $u_g$. After cancellation,
  naturality of `compactPullback` for $g$ with respect to $u_h$ gives
  `compactUnitMap_comp`, first pulling back along $h$ and then along $g$.
* For a finite universal homeomorphism, `compactPullback_app` expresses
  the first step using the adjunction unit for $Lh^*\dashv Rh_*$, the
  proper comparison $Rh_*\simeq Rh_!$ and composition of direct images
  with compact support. Topological invariance
  (`isIso_unit_boundedConstructibleUpperStarLowerStarAdjunction`) makes
  the adjunction unit invertible. All remaining factors are isomorphisms,
  giving `isIso_compactUnitMap`.

The inclusion and `gradedHom ℓ K (-i)` preserve identities, composition and
isomorphisms. Taking the underlying linear maps gives the two functoriality
laws for `compactMap`, and the induced linear equivalence gives bijectivity
in the universal homeomorphism case.
