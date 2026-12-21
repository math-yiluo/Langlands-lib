# Closedness of rational orbits of points fixed by a maximal torus

Module `Langlands.Endoscopy.Weighted.ToralOrbitRational`, namespace
`Langlands.Endoscopy.Weighted.TorusFixedOrbit`.

Throughout, `F` is a field, `G` is a group scheme over `Spec F`, `a : SchemeAction G X` is an
action on an `F`-scheme `X`, and `geometricOrbit a y` is the set of rational points of `X` in
the orbit of `y` under points of `G` with values in an algebraic closure of `F` (module
`Langlands.Endoscopy.Weighted.ToralOrbitDescent`). Rational points carry the canonical topology
`rationalPointTopology F X`.

The main result is `isClosed_range_act_of_torus`. Over a nonarchimedean local field of
characteristic zero, the rational orbit `G(F) • v` of a rational point fixed by a maximal torus
is closed. The proof combines two facts. The geometric orbit is closed (`isClosed_geometricOrbit`).
Each rational orbit inside it is relatively open, by generic smoothness of the orbit map. Then
the rational orbit of `v` is the complement in its geometric orbit of the union of the other
rational orbits, which is open.

## Orbit morphisms and the geometric orbit

`orbitMap a y : G.X ⟶ X` is the orbit morphism `g ↦ g • y`. `comp_orbitMap` and
`rational_comp_orbitMap` compute it on points. `self_mem_geometricOrbit`,
`act_mem_geometricOrbit`, `geometricOrbit_subset_of_mem`, `mem_geometricOrbit_symm` and
`geometricOrbit_eq_of_mem` show that geometric orbits behave as orbits: they contain their base
point, they are stable under `G(F)`, and two of them that meet are equal.

`changeRing_rationalPointEquiv` identifies changing the coefficients of a rational point to an
`F`-algebra `L` with composition with the structure morphism of `ringTest F L`.
`eval_eq_zero_of_mem_geometricOrbit` takes `X` and `G` affine. It shows that a coordinate
function `u` of `X` whose pullback along `orbitMap a y` vanishes also vanishes at every point
`w` of `geometricOrbit a y`. Indeed, `w = g • y` with `g` an `F̄`-point, so `u(w) = (u ∘ orbitMap)(g) = 0`
in `F̄`, and `F → F̄` is injective. `continuous_act` shows that translation by a rational point
of `G` is continuous on rational points of `X`. It is composition with the morphism
`a.act (toUnit X ≫ h) (𝟙 X) : X ⟶ X`, and composition with a morphism is continuous
(`continuous_rationalPointMap`).

## `exists_isOpen_inter_geometricOrbit`

Let `F` be a nonarchimedean local field of characteristic zero, `G` connected reductive with
`G.X` affine and locally of finite type, and `X` affine and locally of finite type. For each
rational point `y` there is an open `U` with `U ∩ geometricOrbit a y = G(F) • y`.

*Proof.* `G.X` is integral, since it is smooth and connected
(`CharacterLatticeProof.isIntegral_of_smooth`), so its coordinate ring is a domain. Both
coordinate rings are of finite type over `F`. Let `φ` be the pullback of coordinate rings along
`orbitMap a y`. `SimultaneousTransfer.exists_isOpen_inter_eq_image` gives `f ≠ 0` and an open
`V` of algebra points of `F[X]` such that `V ∩ Z(ker φ)` is the image of the rational points of
`G` with `f ≠ 0`. `SimultaneousTransfer.exists_eval_ne_zero` gives a rational point `x₀` of `G`
with `f(x₀) ≠ 0`, using that `F` is infinite. Set `U = ⋃_{h ∈ G(F)} h⁻¹ • V`, which is open by
`continuous_act`. If `w ∈ U ∩ geometricOrbit a y`, then `h • w ∈ V` for some `h`. The point
`h • w` also lies in the geometric orbit, so by `eval_eq_zero_of_mem_geometricOrbit` it is in
`Z(ker φ)`. Hence `h • w = g • y` for a rational point `g`, and `w = (h⁻¹ g) • y`. Conversely,
`g • y ∈ (x₀ g⁻¹)⁻¹ • V`, because `x₀ • y` lies in the image of the points with `f ≠ 0`.

## `isClosed_range_act_of_torus`

Let `F` be a nonarchimedean local field of characteristic zero, `G` connected reductive with
`G.X` affine and locally of finite type, `X` affine and locally of finite type, `j : T ⟶ G` a
maximal torus, and `v` a rational point of `X` fixed by every point of `T`. Then
`Set.range fun g : rationalPoints G => a.act g v` is closed in `rationalPointTopology F X`.

*Proof.* Choose for each rational point `z` an open `U z` as in
`exists_isOpen_inter_geometricOrbit`. Write `O` for `geometricOrbit a v` and `R` for
`G(F) • v`. Then `R = O ∩ (⋃_{z ∈ O \ R} U z)ᶜ`. A point of `R` in some `U z` with `z ∈ O \ R`
lies in `G(F) • z`, since `O` is also the geometric orbit of `z`, and this would put `z` in `R`.
A point `w ∈ O \ R` lies in its own `U w`. The set `O` is closed by `isClosed_geometricOrbit`,
and the union is open.
