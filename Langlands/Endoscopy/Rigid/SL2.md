# Rigid inner twists of `SL₂`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §3.2 and §5.1, specialised to `G = SL₂` and
`Z = μ₂`.

The cohomology set `H¹(u → W, Z → G)` depends only on the `K`-points of `Z ⊆ G` with their Galois
action, so for `SL₂` this file works directly with the group `SL₂(K)` (Mathlib's
`Matrix.SpecialLinearGroup (Fin 2) K`) and the points-level `RigidH1` of
`Langlands.Endoscopy.Rigid.Cohomology`.

- `galoisAction`: `Gal(K/F)` acts on `SL₂(K)` entrywise (`smul_apply`). Through
  `UExtension.pointAction` the group `W` then acts via `W → Γ`.
- `center`: the centre of `SL₂(K)`. By Mathlib's `Matrix.SpecialLinearGroup.mem_center_iff` it
  consists of the scalar matrices `r` with `r² = 1`, i.e. `μ₂(K) = {±1}`, the `K`-points of the
  centre `μ₂` of `SL₂`. So `RigidH1 W (SpecialLinearGroup (Fin 2) K) center` is Kaletha's
  `H¹(u → W, μ₂ → SL₂)`.
- `twistedFixed W z`: the matrices `X ∈ M₂(K)` with `z(w) · w(X) · z(w)⁻¹ = X` for all `w ∈ W`,
  where `w(X)` applies `w`'s image in `Γ` to the entries. In Kaletha's §5.1, a rigid inner twist
  `(ξ, z) : G → G'` has `ξ⁻¹ ∘ σ(ξ) = Ad(z̄(σ))`, so the `F`-points of `G'` are the points of `G`
  fixed by `g ↦ z(w) · w(g) · z(w)⁻¹`. The same twisted action on `M₂(K)` has as fixed points the
  `F`-form of `M₂` whose norm-one group is `G'`. When `z` is a rigid cocycle its restriction to
  `u` is central, so the action factors through `Γ`. By Galois descent the fixed points then form
  a quaternion algebra over `F` (this file does not prove this). The inner form of `SL₂` attached
  to `z` is that algebra's group of elements of reduced norm `1`. It is non-split exactly when the
  algebra is a division algebra.
