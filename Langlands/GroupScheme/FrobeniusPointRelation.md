# Frobenius relations of geometric morphisms on tensor-valued points

Module `Langlands.GroupScheme.FrobeniusPointRelation`.

Let `k` be a finite field with algebraic closure `K` and Frobenius
`Frob : x ↦ x ^ q` (`FrobeniusTensorDescent.frobenius k K`). Let `G` and `H` be affine
group schemes over `k`. Take two morphisms `f, g : G_K → H_K` of the underlying schemes
of the base changes to `K`. Suppose they satisfy a Frobenius relation on `K`-points:
`Frob(f(x)) = g(Frob(x))` for every `x ∈ G(K)`. The main theorem shows that, when `G` is
smooth, the same relation holds on all points with values in `K ⊗[k] B`, for every
`k`-algebra `B`, with the Frobenius of `K ⊗[k] B` acting on the field factor. The
relation is used for morphisms such as `θ` and `θ ^ q` conjugated by an isomorphism of
base changes, whose Frobenius relation is known only on `K`-points.

## Results

- `KostantRosenlicht.eq_zero_of_forall_algHom` from
  [Rational points](KostantRosenlicht/Points.md): in a reduced algebra of finite type
  over an algebraically closed field `K`, an element killed by every `K`-algebra map
  to `K` is zero. The algebra is a Jacobson ring, so its nilradical, here `0`, is the
  intersection of its maximal ideals. Each residue field at a maximal ideal is finite
  over `K`, so it equals `K` (`KostantRosenlicht.exists_algHom_ker_eq`).
- `affinePoints_ext`: points of an affine group over such an algebra are determined by
  their specialisations to `K`. Apply the previous result to the differences of their
  coordinates (`Lie.pointCoordinates`, `Lie.pointCoordinates_naturality`).
- `onPoints f C x`: the action of a morphism `f : G_K → H_K` on points with values in a
  `K`-algebra `C`, through `Lie.affineBaseChangeEquiv`. `onPoints_naturality`: it
  commutes with `K`-algebra maps of the coefficients.
- `tensorFrobenius k B`: the Frobenius of the field factor of `K ⊗[k] B`
  (`TensorGaloisPoint.coefficientConjugate`).
- `scalarLift ω : K ⊗[k] R →ₐ[K] C`, the `K`-linear extension of a `k`-algebra map
  `ω : R → C` (`Algebra.TensorProduct.lift`). `tensorFrobenius_comp_scalarLift`:
  `Frob_B ∘ scalarLift ω = scalarLift (Frob_B ∘ ω) ∘ Frob_R`. Both sides are checked on
  pure tensors.
- `Coord G`, `universalPoint G`, `tensorUniversal G`: the coordinate algebra
  `Lie.coordinateAlgebra G`, the identity point of `G` with values in it, and that
  point extended to `K ⊗[k] Coord G`. `eq_affineMap_tensorUniversal`: every point `w`
  with values in a `K`-algebra is the image of `tensorUniversal G` under the scalar lift
  of the coordinates of `w`.
- `tensorFrobenius_onPoints`: the main theorem.

## Proof of the main theorem

*Universal case.* Let `z = tensorUniversal G`. It is fixed by the Frobenius of
`K ⊗[k] Coord G` (`TensorGaloisPoint.conjugate_extend`). Since `G` is smooth over `k`,
`Coord G` is smooth over `k`
(`Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth`), so
`K ⊗[k] Coord G` is reduced
(`Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_of_domain`). It is
also of finite type over `K`. By `affinePoints_ext` it suffices to compare
`Frob(f(z))` and `g(z)` after every `K`-algebra map `π : K ⊗[k] Coord G → K`. Put
`π' = scalarLift (Frob⁻¹ ∘ π ∘ includeRight)`. On pure tensors one checks
`π ∘ Frob_{Coord G} = Frob ∘ π'` as `k`-algebra maps. Then

`π(Frob(f(z))) = Frob(π'(f(z))) = Frob(f(π'(z))) = g(Frob(π'(z))) = g(π(Frob(z))) = π(g(z))`,

using naturality of `onPoints` along the `K`-algebra map `π'`, the hypothesis on the
`K`-point `π'(z)`, and the fixedness of `z`.

*General case.* Write `w = (scalarLift ω)(z)`, where `ω` is the coordinate map of `w`
(`eq_affineMap_tensorUniversal`). Likewise `Frob_B(w) = (scalarLift ω')(z)` with
`ω' = Frob_B ∘ ω`. By `tensorFrobenius_comp_scalarLift`,
`Frob_B ∘ scalarLift ω = scalarLift ω' ∘ Frob_{Coord G}`. Hence

`Frob_B(f(w)) = scalarLift ω'(Frob(f(z))) = scalarLift ω'(g(z)) = g(Frob_B(w))`,

by naturality of `onPoints` and the universal case.
