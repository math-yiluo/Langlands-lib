# An automorphism preserving a hyperspecial subgroup and inverting a split torus

`Langlands.GroupScheme.IntegralModel.hyperspecialTorusInversion` proves
`Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionStatement.{u}`. It gives a
group automorphism of `G(F)` that is a homeomorphism, preserves `M.integralPoints` and inverts
the image of the rational points of a maximal split torus of `M`.

## Proof

1. `hyperspecialGaloisPinning` gives a split torus `S` with a closed embedding `jS` into the
   model and maximal split fibres. Its generic embedding factors through `j : T → G` via
   `s : S_F → T`. The theorem also gives a finite Galois extension `E/F`, a ring `A` with
   fraction field `E` satisfying `A ∩ F = 𝒪[F]` inside `E`, and pinnings of opposite bases
   whose simple-root vectors are permuted by the semilinear Galois action. The supplied
   automorphism `ψ` of `G_E` inverts the pinned torus and has a compatible lift `e` to
   `M.baseChange A E`. Its differential takes each pinned simple-root vector to its
   specified opposite vector.
2. `galoisPinnedTorusInversion` applies to these pinnings and `ψ`. It gives an automorphism
   `φ` over `F` whose scalar extension is `ψ` and for which `j ≫ φ.hom` is inversion on `T`
   followed by `j`. The map `rationalPoints.mapEquiv φ` defines the group isomorphism
   underlying `θ`. `continuous_rationalPointMap` proves continuity of the point maps of
   `φ.hom` and `φ.inv` for the rational-point topology.
3. For each `g ∈ G(F)`, `mem_integralPoints_rationalExtend_iff` uses `A ∩ F = 𝒪[F]` to
   identify membership in `M.integralPoints` with membership of the extended point in
   `(M.baseChange A E).integralPoints`. By `rationalExtend_map` and the scalar-extension
   equation for `φ`, extending `θ(g)` gives `ψ` applied to the extension of `g`.
   `Iso.map_integralPoints e` identifies the image of the extended integral subgroup under
   this point map with that same subgroup. Injectivity of `rationalPoints.mapEquiv ψ`
   and `Subgroup.mem_map_iff_mem` give the membership equivalence and hence the required
   preimage equality for `θ`.
4. For a point `t` of `S_F`, rewrite its image in `G` using the factorization through `T`.
   The composite `s ≫ j ≫ φ.hom` is then `s`, inversion on `T`, and `j` in that order.
   `comp_groupHom_neg_one` evaluates the negative identity of `T` as inversion on points.
   `GrpObj.inv_comp` carries the inverse through `j`, giving the required inversion on the
   image of `t`.
