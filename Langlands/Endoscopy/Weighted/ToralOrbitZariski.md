# Zariski closedness of orbits through a point fixed by a maximal torus

Module `Langlands.Endoscopy.Weighted.ToralOrbitZariski`, namespace
`Langlands.Endoscopy.Weighted.TorusFixedOrbit`.

Throughout, `k` is an algebraically closed field, `G` is a smooth connected affine group scheme
over `Spec k` (an object of `GroupScheme (Spec (CommRingCat.of k))`), and `a : SchemeAction G X`
is an action of `G` on an affine scheme `X` locally of finite type over `k`. A rational point
of `X` is a morphism `Over.mk (𝟙 (Spec k)) ⟶ X`, identified with the image `y.left pt` of the
closed point `pt` of `Spec k`.

The module proves the classical fact that the orbit of a point fixed by a maximal torus is
closed. This is the standard argument through a Borel subgroup: the orbit of the unipotent
radical is closed by the Kostant–Rosenlicht theorem, the torus fixes the point, and properness
of `G/B` makes the `G`-saturation of a `B`-stable closed set closed.

## `inverseTranslate`

`inverseTranslate a : G.X ⊗ X ⟶ X` is the morphism `(g, x) ↦ g⁻¹ • x`.
`comp_inverseTranslate` computes it on points: for `z : T ⟶ G.X ⊗ X`,
`z ≫ inverseTranslate a = a.act (z ≫ fst G.X X)⁻¹ (z ≫ snd G.X X)`.

## `exists_isClosed_saturation`

Let `i : B ⟶ G` be a Borel subgroup (`IsBorelSubgroup i`) and let `Y ⊆ X` be a closed subset
whose rational points are stable under the rational points of `B`. Then there is a closed
`Z ⊆ X` whose rational points are exactly the rational points `x` with `g⁻¹ • x ∈ Y` for some
rational point `g` of `G`.

*Proof.* `IsBorelSubgroup.exists_properQuotient_of_solvableProperFixedPoint`, applied with
`solvableProperFixedPoint`, gives a proper `k`-scheme `Q` and a smooth surjective morphism
`q : G.X ⟶ Q` whose fibres are the cosets of `B`: on every test scheme, `g ≫ q = h ≫ q` exactly
when `g⁻¹ * h` is a point of `B`. Let `E ⊆ G × X` be the preimage of `Y` under `inverseTranslate a`. It is closed. The morphism
`q × 𝟙 : G × X ⟶ Q × X` is smooth, being a base change of `q`, hence flat and universally
open. It is also surjective, so it is an open surjective map. The set `E` is saturated on rational points: if
two rational points `z, z'` of `G × X` have the same image, then they have the same second
coordinate, and their first coordinates differ by a rational point `b` of `B` on the right.
Then the `inverseTranslate a` values differ by the action of `b⁻¹`, and `Y` is `B(k)`-stable.
`isClosed_image_of_saturated` therefore shows that the image of `E` in `Q × X` is closed. The
second projection `Q × X ⟶ X` is a closed map because `Q` is proper. So the image of `E` in
`X`, which is the image of the image of `E` in `Q × X`, is closed. A rational point `x` lies in
it exactly when `g⁻¹ • x ∈ Y` for some rational point `g` of `G`. In one direction this lifts
`x` to a rational point of `E` with `exists_rationalPoint_of_mem_image`. In the other it uses
the point `(g, x)` of `E`.

## `exists_isClosed_orbit_of_torus`

Let `j : T ⟶ G` be a maximal torus (`IsMaximalTorus j`), and let `v` be a rational point of
`X` fixed by every rational point of `T`. Then there is a closed `Z ⊆ X` whose rational points
are exactly the rational points of the orbit `G(k) • v`.

*Proof.* `BorelExistence.maximalToriLieInBorels` puts `T` into a Borel subgroup `i : B ⟶ G`
through a maximal torus `f : T ⟶ B`. `solvableMaximalTorusSemidirect` writes `B` as a
semidirect product: a smooth unipotent normal subgroup `u : U ⟶ B` such that multiplication
`U × T ⟶ B` (`subgroupMultiplication u f`) is an isomorphism, so every rational point of `B`
is a product `f(t) · u(n)`. By `unipotentAffineOrbitClosed`, the orbit
morphism of the restricted action of `U` through `v` has closed image `V`. Its rational
points are the points `n • v`, with `n` a rational point of `U`. They are stable under `B(k)`:
for `b = f(t) u(n₀)`, the point `b • (n • v)` equals `(f(t) u(n₀ n) f(t)⁻¹) • v`, because `f(t)`
fixes `v`, and `U` is normal in `B`. `exists_isClosed_saturation` applied to `V` gives the
closed set `Z`. Its rational points are the points `g • (n • v)`, i.e. the orbit `G(k) • v`.
