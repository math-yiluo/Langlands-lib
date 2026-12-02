# The pencil of divisors spanned by two sections of a line bundle on a curve

The module `Langlands.AbelianScheme.CurveHilbertPencil` constructs the pencil
`σ₁ + t σ₂` of two morphisms `σ₁ σ₂ : M ⟶ L` of invertible modules on
`C_T = C ×_k T`, for a curve `c : C ⟶ Spec k` over a field and a `k`-scheme
`T`. It proves that when `T` is the spectrum of a field and the zero schemes of
`σ₁` and `σ₂` are distinct points `D₁ ≠ D₂` of `Hilb^d_{C/k}(T)`, the zero
scheme of the pencil is a point of `Hilb^d_{C/k}(𝔸¹_T)`. This point
restricts to `D₁` at `t = 0`. On the locus `t ≠ 0` it agrees with the pencil
`σ₂ + t σ₁` pulled back along `t ↦ t⁻¹`. So the two pencils glue to a family
of divisors parametrized by `ℙ¹_T`. The gluing is done in the module
`Langlands.AbelianScheme.CurveHilbertLinearEquivalenceReduction`. All
declarations lie in the namespace `Langlands.AbelianScheme.CurveHilbertPencil`.

The construction is the pencil spanned by two divisors in a linear system:
J. S. Milne, *Jacobian varieties* (registered as
`milne-jacobian-varieties-1986-author-2021`), Exercise 3.14 (PDF p. 13),
identifies `|D|` with the projective space of `Γ(C, 𝒪(D))` inside
`C^(d)`. Zero schemes of morphisms of modules, their pullbacks and the
criterion for relative effective Cartier divisors are those of the
`weil-conjectures` package (`Modules.Hom.zeroLocus`,
`Modules.Hom.comap_zeroLocus`,
`Scheme.IdealSheafData.IsLocallyPrincipal.isInvertible_and_flat`). The
Hilbert functor is `hilbertPresheaf` with the condition
`IsHilbertSubscheme`: finite, flat and locally of finite presentation over the
base, with fibres of rank `d`.

## The affine line over a `k`-scheme

- `line T` is the affine line `𝔸¹_T` as an object of `Over (Spec k)`.
  `lineProj T : line T ⟶ T` is its projection and `lineZero T : T ⟶ line T`
  its zero section, with `lineZero_lineProj`.
- `coordX c T` is the coordinate `t` of `𝔸¹_T`, pulled back to a global
  function on `C ×_k 𝔸¹_T`.
- `q c T : C ×_k 𝔸¹_T ⟶ C ×_k T` is the base change of `lineProj T`.
- `lineUnits T` is the basic open `D(t) ⊆ 𝔸¹_T` as a `k`-scheme.
  `lineUnitsι T` is its inclusion, and `lineUnitsInv T : D(t) ⟶ 𝔸¹_T` is the
  inversion `t ↦ t⁻¹`.

## The pencil

- `pencilHom c σ₁ σ₂ = q^* σ₁ + t · q^* σ₂`, a morphism
  `q^* M ⟶ q^* L` on `C ×_k 𝔸¹_T`.
- `comap_zeroLocus_pencilHom`: for `g : Y ⟶ C ×_k 𝔸¹_T`, the pullback of the
  zero scheme of the pencil is the zero scheme of
  `g^* q^* σ₁ + (g^* t) · g^* q^* σ₂`. This holds because zero schemes of
  morphisms of invertible modules commute with pullback, and pullback of
  modules is additive and commutes with multiplication by functions.
- `zeroLocus_smulHom_comp`: multiplying by a unit does not change a zero
  scheme. `smulHom_neg`: multiplication by `-a` is the negative of
  multiplication by `a`.
- `zeroLocus_pullback_map_pullback_map`: the zero scheme of `g^* f^* σ` is the
  pullback of the zero scheme of `σ` along `g ≫ f`.

## The fibres

- `isPullback_fiberι_q`: the fibre of `C ×_k 𝔸¹_T ⟶ 𝔸¹_T` over a point `s`
  is the base change of `C_T` along `Spec κ(s) ⟶ T`.
- `fiberι_appTop_coordX`: on that fibre, `t` is the constant `t(s) ∈ κ(s)`.
- `eq_of_comap_eq_of_isPullback` (fpqc descent): in a pullback square whose
  bottom map is flat, surjective and quasi-compact, pulling back ideal sheaves
  along the top map is injective. Proof: the top map is again flat, surjective
  and quasi-compact, and it generates a covering of the fpqc topology. The
  package lemma
  `Scheme.IdealSheafData.eq_of_forall_comap_eq_of_mem_fpqcTopology` says that
  ideal sheaves with equal pullbacks along such a covering are equal.
- `isInvertible_comap_fiberι_pencil` (the fibres of the pencil). Let `T` be
  the spectrum of a field, `c` smooth of relative dimension one and
  geometrically connected, and `σ₁, σ₂` with zero schemes `D₁ ≠ D₂` in
  `Hilb^d_{C/k}(T)`. Then for every `s ∈ 𝔸¹_T` the pencil's zero scheme
  restricted to the fibre over `s` is an invertible ideal sheaf. Proof, by
  `comap_zeroLocus_pencilHom` and `fiberι_appTop_coordX`. If `t(s) = 0`, the
  restriction is the base change of `D₁`. The ideal sheaf of `D₁` is
  invertible (`IsHilbertSubscheme.isInvertible`) and `D₁` is flat over `T`,
  so its base change is invertible (`IsInvertible.comap_of_isPullback`).
  Otherwise `t(s)` is a unit `u`, and the fibre is integral, since `c` is
  geometrically integral (smooth and geometrically connected,
  `GeometricallyIrreducible.of_smooth_of_geometricallyConnected`). On an
  integral scheme the zero scheme of a nonzero morphism of invertible
  modules is invertible (`Modules.Hom.isInvertible_zeroLocus`). If
  `σ₁ + u σ₂` vanished on the fibre, the base changes of `σ₁` and `-u σ₂`
  would agree, so the base changes of `D₁` and `D₂` to the fibre would be
  equal by `zeroLocus_smulHom_comp`. Fpqc descent along
  `Spec κ(s) ⟶ T`, which is surjective as `T` is a point, would then give
  `D₁ = D₂`.

## The family over the affine line

- `comap_lineZero_zeroLocus_pencilHom`: along the zero section the pencil's
  zero scheme pulls back to the zero scheme of `σ₁`, as `t` vanishes there.
- `isHilbertSubscheme_pencil` (the pencil is a family of divisors). Under the
  hypotheses of `isInvertible_comap_fiberι_pencil`, with `c` also proper, the
  zero scheme of `pencilHom c σ₁ σ₂` is a point of `Hilb^d_{C/k}(𝔸¹_T)`.
  Proof: the zero scheme is locally principal
  (`Modules.Hom.isLocallyPrincipal_zeroLocus`). The morphism
  `C ×_k 𝔸¹_T ⟶ 𝔸¹_T` is smooth of relative dimension one, hence flat and
  locally of finite presentation. With the fibre lemma, the criterion
  `IsLocallyPrincipal.isInvertible_and_flat` shows that the zero scheme is
  invertible and flat over `𝔸¹_T`. Properness then makes it finite and locally
  of finite presentation (`isFinite_and_locallyOfFinitePresentation`). Its
  fibre rank is locally constant (`Scheme.Hom.isLocallyConstant_finrank`) on
  the connected (integral) scheme `𝔸¹_T`. So it is the rank at a point of the
  zero section. There it is the rank of the base change along the zero section
  (`Scheme.Hom.finrank_of_isPullback`), which is the rank `d` of `D₁`.

## The overlap of the two charts

- `penAt g a σ₁ σ₂ = g^* σ₁ + a · g^* σ₂` for `g : Y ⟶ X` and `a ∈ Γ(Y, ⊤)`.
- `zeroLocus_penAt_pullback_map`: `penAt h a (f^* σ₁) (f^* σ₂)` and
  `penAt (h ≫ f) a σ₁ σ₂` have the same zero scheme. They differ by the
  isomorphism `(h ≫ f)^* ≅ h^* f^*`, which commutes with multiplication by
  functions.
- `zeroLocus_penAt_swap`: for a unit `u`, `σ₁ + u σ₂` and `σ₂ + u⁻¹ σ₁` have
  the same zero scheme, because the second is `u⁻¹` times the first.
- `comap_zeroLocus_pencilHom_eq_swap`: let `ι, τ : V ⟶ 𝔸¹_T` agree after
  projecting to `T`, and let the pullbacks of `t` along them be inverse units.
  Then the pencil `σ₁ + t σ₂` pulled back along `ι` and the pencil
  `σ₂ + t σ₁` pulled back along `τ` have the same zero scheme.
- `comap_lineUnits_zeroLocus_pencilHom` (the pencil on the overlap of the
  charts): the case `ι = lineUnitsι T`, `τ = lineUnitsInv T` and
  `u = t|_{D(t)}`.
