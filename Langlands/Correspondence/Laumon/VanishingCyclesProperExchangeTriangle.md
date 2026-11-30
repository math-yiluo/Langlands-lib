# The proper exchange of the vanishing-cycles triangles

Module `Langlands.Correspondence.Laumon.VanishingCyclesProperExchangeTriangle`. It proves the
existence assertion of the first part of the Library statement
`Langlands.Henniart.Laumon.VanishingCyclesProperExchangeStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`): the square of specialization formed by the
base change map of the special-fibre square and the pushforward exchange of nearby cycles
extends to a morphism of the vanishing-cycles triangles. The proof completes this commutative
square to a morphism of distinguished triangles. It uses only a morphism of models `φ` with
`φ.total = a` and a commutative square `sq` of special fibres, for every commutative condensed
ring `Λ`: no properness of `a`, no cartesian square and no condition on the coefficients.

For comparison with the classical theory: the vanishing-cycles triangle is SGA 7 XIII
(2.1.2.4), p. 100, `sp^* i^* K ⟶ (RΨ(K))_η ⟶ RΦ(K) ⟶ (sp^* i^* K)[1]`, on the étale topos of
`X_s ×_s η`. Here `sp : X_s ×_s η ⟶ X_s` is the projection of étale topoi of SGA 7 XIII
(1.2.4.1), p. 91. The term `(RΨ(K))_η` is the generic component of `RΨ(K)`, which lives on
`X_s ×_s S`, in the notation of SGA 7 XIII (2.1.2.2), p. 99; the diagram on p. 100 prints it as
`RΨ_η(K_s)`. The triangle `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` used here is the geometric version
on the strict special fibre, with no Galois action. The classical comparison of nearby cycles
under a pushforward is SGA 7 XIII (2.1.7.1), p. 101, the morphism
`RΨ Rf_* ⟶ Rf_* RΨ`, invertible for proper `f` by the proper base change theorem, in the
setting of SGA 7 XIII 2.1.1, p. 98 (a henselian trait, coefficients in a torsion ring prime to
the residue characteristic). The pushforward exchange `φ.pushforwardExchange Λ` plays the role of
that comparison here.

## Setting

Let `Λ` be a commutative condensed ring and `k` a field. For two charts
`f₁ : X₁ ⟶ Spec A₁`, `f₂ : X₂ ⟶ Spec A₂` with `ιₙ : Aₙ →+* endStrictRing k`, let
`Mₙ = traitNearbyModel ιₙ fₙ`, with special fibre `iₙ`. Let `a` be a morphism of the strict
charts, `a'` a morphism of their special fibres, `φ : M₁.Hom M₂ a a'` a morphism of models with
`φ.total = a`, and `sq : CommSq M₁.i a' a M₂.i` the square of special fibres. For a complex `K`
on the first strict chart, `chartVanishingTriangle Λ f K` is the chosen distinguished triangle
`Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` on the specialization map `chartSpecialization Λ f K`.

Write `μ_K` for the component at `K` of the mate of `(pullbackSquareComparison Λ sq).hom` along
`La^* ⊣ Ra_*` and `La'^* ⊣ Ra'_*` (the base change map of `sq`), and `χ_K` for the component of
the pushforward exchange `φ.pushforwardExchange Λ`.

## Results

- `exists_triangle_hom_of_comm`: in a pretriangulated category, for distinguished triangles
  `T₁`, `T₂` and morphisms `u : T₁.obj₁ ⟶ T₂.obj₁`, `v : T₁.obj₂ ⟶ T₂.obj₂` with
  `T₁.mor₁ ≫ v = u ≫ T₂.mor₁`, there is a morphism of triangles `θ : T₁ ⟶ T₂` with
  `θ.hom₁ = u` and `θ.hom₂ = v`. The third component comes from Mathlib's
  `complete_distinguished_triangle_morphism`, which also gives the two remaining squares.
- `chartVanishingTriangle_distinguished`: the vanishing-cycles triangle is distinguished (it is
  a chosen distinguished triangle, `chosenCoconeTriangle_distinguished`).
- `mapTriangle_chartVanishingTriangle_distinguished`: its image under `Ra'_*` is distinguished,
  because `Ra'_*` is a triangulated functor (the weil-conjectures instance
  `isTriangulated_rightDerivedLowerStar`).
- `chartVanishingTriangle_mor₁_comp_pushforwardExchange`: the square
  `sp_{Ra_* K} ≫ χ_K = μ_K ≫ Ra'_*(sp_K)`, read on the first morphisms of the two triangles. It
  is the pushforward clause of the naturality of specialization,
  `chartSpecialization_pushforwardExchange` (module
  `Langlands.Correspondence.Laumon.NearbySpecializationProof`).
- `exists_vanishingCyclesProperExchange`: there is a morphism of triangles
  `θ : chartVanishingTriangle Λ f₂ (Ra_* K) ⟶ Ra'_*(chartVanishingTriangle Λ f₁ K)` with
  `θ.hom₁ = μ_K` and `θ.hom₂ = χ_K`. This is `exists_triangle_hom_of_comm` applied to the three
  previous results.
- `exists_isVanishingCyclesProperExchange`: the same morphism, with the two conditions stated as
  `IsVanishingCyclesProperExchange Λ φ sq K θ`.
- `isIso_hom₃_of_vanishingCyclesProperExchange`: for every morphism `θ` between these two
  triangles, if `θ.hom₁` and `θ.hom₂` are invertible, so is `θ.hom₃` (Mathlib's
  `isIso₃_of_isIso₁₂`, a consequence of the five lemma for distinguished triangles).

## Lean notes

`IsVanishingCyclesProperExchange` was elaborated in its own module, where the proofs nested in
its body became auxiliary theorems; the type of `exists_vanishingCyclesProperExchange` keeps
them inline. The two propositions agree up to these proofs, but the kernel's direct comparison
of them times out. `exists_isVanishingCyclesProperExchange` therefore unfolds the definition and
passes between the two types with the Library tactic `exact_mod_proofs`
(module `Langlands.Tactic.ExactModProofs`).
