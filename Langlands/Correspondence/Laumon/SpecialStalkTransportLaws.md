# Laws of the transport of stalks along endomorphisms of the special fibre

`specialStalkTransport` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`) maps the coefficient
complex of the stalk of `C` at a point `x` of the strict special fibre to that
of `C'`. Its data are an endomorphism `s` of the special fibre, a map
`m : Ls^* C ⟶ C'` and an endomorphism `e` of the point with `x ≫ s = e ≫ x`.
It is the derived coefficient sections of a map adjoint, through the counit
of `Lπ^* ⊣ Rπ_*` for the structure map `π` of the point, to the composite

    Le^* Lπ^* (Rπ_* Lx^* C) ⟶ Le^* Lx^* C ≅ Lx^* Ls^* C ⟶ Lx^* C'.

Here `Le^* Lπ^* ≅ Lπ^*` because `e ≫ π = π`. This module proves three laws for
this transport.

## Statements

- `specialStalkTransport_eq`: the transport is the image under the derived
  coefficient sections of the adjoint of the pullback comparison of the square
  `x ≫ s = e ≫ x`, followed by `Lx^* m`.
- `specialStalkTransport_comp` (composition law): suppose `s₂ ≫ s₁ = s₁₂` and
  `e₂ ≫ e₁ = e₁₂`. The transport along `s₁₂`, `e₁₂` and the map

      L(s₁₂)^* C₀ ≅ Ls₂^* Ls₁^* C₀ ⟶ Ls₂^* C₁ ⟶ C₂

  is the transport along `(s₁, m₁, e₁)` followed by the transport along
  `(s₂, m₂, e₂)`.
- `isIso_specialStalkTransport`: the transport is an isomorphism when `e` and
  `m` are isomorphisms.

## Proofs

The laws are first proved for arbitrary adjunctions and families of functors in
the section `Abstract`, as the module
`Langlands.Correspondence.Laumon.NearbyCyclesGaloisStalk` does for the stalk
action of a single complex.

- `transport_comp_three` is the composition law of semilinear maps
  `θ_K ≫ Lx(m)` between three objects. It follows from a pasting law for the
  comparisons `θ`.
- `homEquiv_comp_three` and `map_homEquiv_comp_three` give the same law for
  the adjoints through the counit, and for their images under a functor `R`.
- `isIso_homEquiv_comp_counit` shows such an adjoint is an isomorphism when the
  functor `LT` is fully faithful and the comparison and the transport are
  isomorphisms. The proof checks that the induced map on every Yoneda set is a
  composite of bijections.

The concrete statements then follow.

- `pullbackSquareComparison_hom_app_comp_map_eq` identifies the pullback
  comparison of the square, followed by `Lx^* m`, with the composite in the
  definition of `specialStalkTransport`. `stalkTransport_eq_aux` states the
  resulting formula in the shape of the Library body, for an arbitrary scheme
  and point.
- `specialStalkTransport_eq` unfolds `specialStalkTransport` and its `let`s
  (local tactic `inline_lets`). It then matches the result with
  `stalkTransport_eq_aux` by `exact_mod_proofs_lenient` (module
  `Langlands.Tactic.ExactModProofsLenient`). The Library body carries abstracted
  proofs whose propositions are written with `Ab`, where the lemma has
  `AddCommGrpCat`.
- `specialStalkTransport_comp` rewrites the three transports by
  `specialStalkTransport_eq` and applies `map_homEquiv_comp_three`. The pasting
  hypothesis is `pullbackSquareComparison_hom_app_paste_of_eq`, together with
  `leftDerivedUpperStarCompOfEq_hom_app_assoc'` for the identifications of the
  point.
- `isIso_specialStalkTransport` applies `isIso_homEquiv_comp_counit`. Here
  `Le^*` is an equivalence because `e` is an isomorphism
  (`leftDerivedUpperStarEquivalenceOfIsIso`).
