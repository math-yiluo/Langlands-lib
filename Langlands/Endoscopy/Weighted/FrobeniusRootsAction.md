# The action of the roots of unity defined by a Frobenius-compatible automorphism

Module `Langlands.Endoscopy.Weighted.FrobeniusRootsAction`.

Let `k` be a finite field with `q` elements, `K` its algebraic closure and
`σ = Frob : x ↦ x ^ q` (`FrobeniusTensorDescent.frobenius k K`). Let `G` be a smooth
affine group scheme over `k`, `m ≠ 0`, and `ζ ∈ K` a primitive `m`-th root of unity.
Let `θ` be an automorphism of the base change `G_K` with `θ ^ m = 1`. Suppose `θ`
satisfies the Frobenius relation `σ ∘ θ = θ ^ q ∘ σ` on `K`-points
(`FrobeniusRelation θ`). The main theorem, `exists_action`, builds an action `a` of
`μ_m = FiniteOrderAction.rootsGroup k m` on `G` over `k` whose automorphism
`θ_ζ = GradedNilpotent.rootTwist a ζ` of `G_K` is `θ`.

Over `K` the action is the usual one: `μ_m` is the constant group `ℤ/m` there, and the
generator `ζ` acts through `θ`. The point is to descend it to `k`. A point
`u ∈ μ_m(B)` is a unit `v` of `B` with `v ^ m = 1`, and it splits `K ⊗[k] B` into the
factors on which `1 ⊗ v` equals `ζ ^ i`. The action of `u` on `g ∈ G(B)` is the point
of `G(K ⊗[k] B)` that equals `θ ^ i(g)` on the `i`-th factor. The Frobenius relation
makes this point Frobenius-fixed, so it comes from `G(B)`. This is Galois descent of
the action along `K / k`, carried out on points with values in arbitrary `k`-algebras.

## Morphisms of the base change on points

`onPoints f C x` (module `Langlands.GroupScheme.FrobeniusPointRelation`) is the action
of a morphism `f : G_K → H_K` on points with values in a `K`-algebra `C`.

- `onPoints_id`, `onPoints_comp`, `onPoints_powHom_mul`: it is functorial, and powers
  of an automorphism act multiplicatively.
- `agreeOn_onPoints`: it preserves agreement over an idempotent (`IdempotentMix.AgreeOn`).
  By `IdempotentMix.agreeOn_iff`, agreement over `e` is equality in `C ⧸ (1 - e)`, and
  `onPoints` is natural in `K`-algebra maps.
- `onPoints_ext`: two morphisms `f, g : G_K → H_K`, with `G` smooth, are equal when they
  agree on `K`-points. The coordinate algebra of `G` is smooth over `k`, so
  `K ⊗[k] Coord G` is reduced. By `FrobeniusPointRelation.affinePoints_ext`, `f` and `g`
  agree on the universal point `tensorUniversal G`, hence on all points with values in
  `K`-algebras (`eq_affineMap_tensorUniversal`). Applied to the coordinate presentation
  of `G_K`, which is an epimorphism, this gives `f = g`.

## The Frobenius relation

- `FrobeniusRelation θ`: for every `x ∈ G(K)`, `σ(θ(x)) = θ ^ q(σ(x))`, with `θ ^ n`
  written `FiniteOrderAction.powHom θ n`.
- `frobenius_powHom`: then `σ ∘ θ ^ n = θ ^ (q n) ∘ σ` on `K`-points, by induction on `n`.
- `tensorFrobenius_powHom`: the same relation on points with values in `K ⊗[k] B`, with
  the Frobenius of the field factor, by `FrobeniusPointRelation.tensorFrobenius_onPoints`.
  This uses that `G` is smooth.
- `tensorFrobenius_smul`: the Frobenius of `K ⊗[k] B` is `σ`-semilinear.

## Points of `μ_m`

- `rootValue u ∈ B`: the value at the generator `1 ∈ ℤ/m` of a point `u ∈ μ_m(B)`,
  through the character `DiagonalizableCharacter.evalCharacter`. `rootValue_pow`
  (`rootValue u ^ m = 1`, from `characterValue_nsmul`), `rootValue_one`,
  `rootValue_mul` and `rootValue_affineMap` (naturality).
- `tensorValue u = 1 ⊗ rootValue u ∈ K ⊗[k] B`, with the same properties.
  `tensorMap_tensorValue`: naturality along `K ⊗ f`.

## The construction

Fix `ζ` primitive (`hζ`), `θ ^ m = 1` (`hθ`) and the Frobenius relation (`hF`).

- `coprime_card`: `q` is prime to `m`. `q` is a power of the characteristic `p`, and
  `p ∤ m` because `m ≠ 0` in `K`.
- `completeOrthogonalIdempotents`: the eigen-idempotents
  `e_i(u) = RootIdempotents.idem ζ (tensorValue u) i` of `K ⊗[k] B` form a complete
  orthogonal family (`RootIdempotents.completeOrthogonalIdempotents_idem`).
- `piece θ g i = θ ^ i(g)`, the image of `g ∈ G(B)` in `G(K ⊗[k] B)` moved by `θ ^ i`.
  `piece_natCast`, `onPoints_piece` (`θ ^ a` carries `piece b` to `piece (a + b)`, by
  `θ ^ m = 1`) and `piece_of_eq_zero` give its basic properties.
- `glued hζ θ u g = IdempotentMix.mix` of the pieces: the point of `G(K ⊗[k] B)` that
  agrees with `θ ^ i(g)` over `e_i(u)` for every `i` (`agreeOn_glued`,
  `eq_glued_iff`).
- `glued_fixed`: the glued point is fixed by the Frobenius of the field factor. Since
  `q` is a unit mod `m`, each `j` is `q i` for a unique `i`. The Frobenius fixes
  `tensorValue u`. It is `σ`-semilinear with `σ ζ = ζ ^ q`, so it carries `e_i(u)` to
  `e_{q i}(u) = e_j(u)` (`RootIdempotents.map_idem`). By `tensorFrobenius_powHom`, and
  since the image of `g` is fixed, it carries `θ ^ i(g)` to `θ ^ (q i)(g) = θ ^ j(g)`.
  So the Frobenius image of the glued point agrees with `θ ^ j(g)` over `e_j(u)` for
  every `j`.
- `pointAct u g`: the descent of the glued point to `G(B)`
  (`FrobeniusTensorDescent.descend`). `extend_pointAct` and `pointAct_eq_iff`
  characterise it by its image in `G(K ⊗[k] B)`.
- `pointAct_one`: `tensorValue 1 = 1 = ζ ^ 0`, so `e_0 = 1` and `e_i = 0` for `i ≠ 0`
  (`RootIdempotents.idem_algebraMap`), and `piece 0` is the image of `g`.
- `pointAct_mul_right`: the pieces of `g g'` are the products of the pieces, and
  agreement over an idempotent respects products (`IdempotentMix.AgreeOn.mul`).
- `pointAct_naturality`: for `f : B → B'`, the map `K ⊗ f` carries `e_i(u)` to
  `e_i(f u)` (`map_idem` with `σ = id`) and pieces to pieces.
- `pointAct_mul`: `u u'` acts as `u` after `u'`. The products `e_a(u) e_b(u')` sum to
  `1`, so it suffices to compare the two points over each of them
  (`IdempotentMix.AgreeOn.of_forall_mul`). There `1 ⊗ v_u v_{u'}` acts by `ζ ^ (a + b)`.
  By `RootIdempotents.idem_mul_of_mul_eq`, `e_i(u u')` restricted to this factor is the
  whole factor for `i = a + b` and `0` otherwise. For `i = a + b`, the point for `u`
  acting on `pointAct u' g` agrees with `θ ^ a` of the glued point for `u'`. That in
  turn agrees with `θ ^ a(θ ^ b(g)) = θ ^ (a + b)(g)` (`agreeOn_onPoints`,
  `onPoints_piece`).
- `action hζ hθ hF : AutomorphicAction μ_m G`: the action given by
  `AffinePointAction.ofAffinePoints` from `pointAct`. `action_act`: on `B`-points it is
  `pointAct`.

## `θ_ζ = θ`

- `pointAct_of_rootValue`: on `K`-points, a point `u ∈ μ_m(K)` with `rootValue u = ζ`
  acts through `θ`. Apply the multiplication map `μ : K ⊗[k] K → K`, which is a left
  inverse of the extension of points. It sends `tensorValue u` to `ζ = ζ ^ 1`, so it
  sends `e_1(u)` to `1` (`map_idem`, `idem_algebraMap`). Hence the image of the glued
  point is the image of `piece 1 = θ(x)`.
- `rootTwist_action`: `(GradedNilpotent.rootTwist (action hζ hθ hF) ζ _).hom = θ`. Both
  are morphisms of group schemes over `K`. By `onPoints_ext` it suffices to compare them
  on `K`-points. There `θ_ζ` acts by the base-changed action at the constant point `ζ`
  of `μ_m` (`GradedNilpotent.comp_rootTwist_hom`,
  `AutomorphicAction.affineBaseChangeEquiv_act`). The generator value of that point is
  `ζ` (`GradedNilpotent.constantPoint_rootBasePoint`,
  `GradedNilpotent.characterValue_rootBasePoint`), so `pointAct_of_rootValue` applies.
- `exists_action`: the main theorem, with `a = action hζ hθ hF`.
