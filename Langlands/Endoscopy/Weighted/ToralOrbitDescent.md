# Descent of the geometric orbit of a point fixed by a maximal torus

Module `Langlands.Endoscopy.Weighted.ToralOrbitDescent`, namespace
`Langlands.Endoscopy.Weighted.TorusFixedOrbit`.

Throughout, `F` is a field with algebraic closure `F̄ = AlgebraicClosure F`, `G` is a group
scheme over `Spec F`, `a : SchemeAction G X` is an action of `G` on an `F`-scheme `X`, and
`bm = toAlgebraicClosure F : Spec F̄ ⟶ Spec F`. The module takes the closedness of orbits over
`F̄` from `Langlands.Endoscopy.Weighted.ToralOrbitZariski` and draws a conclusion about rational
points of `X` over `F`.

## The geometric orbit

`geometricOrbit a y` is the set of rational points `w` of `X` such that `w = g • y` for some
point `g` of `G` with values in `F̄`. Points with values in `F̄` are morphisms
`ringTest F F̄ ⟶ G.X`, and both `w` and `y` are pulled back to `ringTest F F̄` in the equation.

`closureTestIso` identifies `ringTest F F̄` with the `F`-scheme underlying the identity test
`Over.mk (𝟙 (Spec F̄))` over `F̄`. `closureExtend y` is the scalar extension of a rational point
`y` to a rational point of the base change `(Over.pullback bm).obj X`. It is the adjoint
transpose of `toUnit _ ≫ y` under `Over.mapPullbackAdj bm`. `closureExtend_fst` shows that its
first projection is the composite of `Spec F̄ ⟶ Spec F` with `y`.
`eq_closureExtend_of_fst_eq` shows that the only point of the base change that lies over the
point `y.left (closedPoint F)` is `(closureExtend y).left (closedPoint F̄)`. The proof uses
`Scheme.Pullback.exists_preimage_pullback` and the fact that `Spec F̄` has one point.

`mem_geometricOrbit_iff` restates membership through the base-changed action
`Lie.pullAction bm a` of `(GroupScheme.baseChange bm).obj G`: `w ∈ geometricOrbit a y` exactly
when `closureExtend w = g • closureExtend y` for some `F̄`-point `g` of the base-changed group.
Its proof transports both sides along the adjunction `Over.mapPullbackAdj bm` and
`closureTestIso`.

## `isClosed_geometricOrbit`

Let `F` carry a T1 topology, let `G` be connected reductive (`IsConnectedReductive G`), let `X`
be affine and locally of finite type over `F`, and let `v` be a rational point of `X` fixed by
every point (on every test scheme) of a maximal torus `j : T ⟶ G`. Then `geometricOrbit a v`
is closed for the canonical topology `rationalPointTopology F X`.

*Proof.* After base change to `F̄`, `G` stays smooth, affine and connected
(`IsConnectedReductive.baseChange_toAlgebraicClosure`), and `j` stays a maximal torus
(`maximalTorusBaseChange`). The scalar extension `closureExtend v` is fixed by the rational
points of the base-changed torus: the adjunction `Over.mapPullbackAdj bm` carries the
fixedness equation to the hypothesis on `v`. `exists_isClosed_orbit_of_torus` gives a closed set
`Z` in the base change of `X` whose rational points are those of the orbit of
`closureExtend v`. The projection `pullback X.hom bm ⟶ X.left` is a closed map, because it is
the base change of the integral morphism `Spec F̄ ⟶ Spec F`. By `mem_geometricOrbit_iff` and
`eq_closureExtend_of_fst_eq`, a rational point `w` lies in `geometricOrbit a v` exactly when its
point `w.left (closedPoint F)` lies in the closed image of `Z`.
`SimultaneousTransfer.isClosed_setOf_rationalPoint_mem` shows that the rational points with
image point in a Zariski closed set form a closed set for `rationalPointTopology F X`.
