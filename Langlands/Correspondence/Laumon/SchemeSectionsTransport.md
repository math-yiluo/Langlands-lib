# Transport of derived sections along morphisms over a base

This module builds on `SchemeSectionsHom`, where `Hⁿ(Y, P)` for a complex `P` on
a scheme `Y` is identified with the morphisms `Lπ*(Λ[-n]) ⟶ P` out of the
pullback of the shifted regular module (`schemeSectionsUnit`). It contains
auxiliary constructions and lemmas only; it states no result of the literature.
Its purpose is to write every arithmetic action that appears on such groups as
one canonical operation, so that comparisons between actions reduce to
functoriality.

## Transport

Let `C` be a complex on a scheme `S`, let `a : Y ⟶ S` and `a' : Y' ⟶ S` be
structure maps, and let `φ : Y' ⟶ Y` satisfy `h : φ ≫ a = a'`. The transport
`schemeSectionsTransport φ h n` sends `w : Lπ*(Λ[-n]) ⟶ La* C` to the restriction
of `w` along `φ` (`schemeSectionsRestrict`) followed by the composition
isomorphism `Lφ* La* C ≅ La'* C` transported along `h`
(`leftDerivedUpperStarCompOfEq`). For an endomorphism `s` of `Y` with
`s ≫ a = a` this is the action of `s` on `Hⁿ(Y, La* C)` obtained from the
canonical isomorphism `Ls* La* ≅ La*`.

- `schemeSectionsTransport_congr`: transport along equal morphisms agrees.
- `schemeSectionsTransport_transport` (functoriality): transport along `ψ` and
  then along `φ` is transport along `φ ≫ ψ`. The proof combines
  `schemeSectionsRestrict_restrict_of_eq` (restriction along `b` then `a` is
  restriction along `a ≫ b` followed by the transported composition isomorphism)
  with the associativity coherence `leftDerivedUpperStarCompOfEq_inv_app_assoc`.
- `schemeSectionsTransport_comm`: if `φ ≫ s = s' ≫ φ` for endomorphisms `s` of
  `Y` and `s'` of `Y'` over `S`, transport along `φ` carries the action of `s`
  to the action of `s'`. Both sides are transport along the same morphism, by
  functoriality.
- `schemeSectionsTransport_comp_compOfEq`: for `b : S ⟶ S₀` and a complex `C₀`
  on `S₀`, transport into `La* Lb* C₀` followed by the comparison with
  `L(a' ≫ b)* C₀` equals transport of the compared morphisms into
  `L(a ≫ b)* C₀`. This is the same associativity coherence.
- `schemeSectionsTransport_pullbackSquareComparison`: let `ε : Y ⟶ T` and
  `π : T ⟶ S`, and let `g` and `s` be endomorphisms of `Y` and `T` with
  `ε ≫ s = g ≫ ε` (`sq`) and `s ≫ π = π`. On morphisms into `Lε* Lπ* Q`, the
  action that restricts along `g`, applies the pullback comparison
  `Lg* Lε* ≅ Lε* Ls*` of the square (`pullbackSquareComparison`), and then
  `Lε*` of the composition isomorphism `Ls* Lπ* Q ≅ Lπ* Q`, becomes the action of
  `g` on `L(ε ≫ π)* Q` after composing with the comparison
  `Lε* Lπ* Q ≅ L(ε ≫ π)* Q`. The proof expands the pullback comparison as
  composition isomorphisms around an `eqToHom` (`pullbackSquareComparison_hom_app`)
  and applies the associativity coherence on both sides of the square;
  `eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app_of_eq` and
  `leftDerivedUpperStarCompOfEq_rfl_hom_app` are the two small coherence steps
  used.
- `schemeSectionsTransport_comp_of_pullbackSquareComparison`: the same square
  read in the other direction, for a comparison map into a third base. Let
  `j : Y ⟶ T`, `g : T ⟶ S` and `γ : Y ⟶ S₀`, let `τ` and `s` be endomorphisms of
  `Y` and `T` with `j ≫ s = τ ≫ j`, `s ≫ g = g` and `τ ≫ γ = γ`, and let
  `e : Lj* Lg* C ⟶ Lγ* M` satisfy the compatibility `he`: `Lτ* e` followed by
  `Lτ* Lγ* M ≅ Lγ* M` equals the pullback comparison of the square, followed by
  `Lj*` of `Ls* Lg* C ≅ Lg* C`, followed by `e`. Then
  `u ↦ (u ≫ (L(j ≫ g)* C ≅ Lj* Lg* C)) ≫ e` carries the transport along `τ` over
  `S` to the transport along `τ` over `S₀`. The proof applies
  `schemeSectionsTransport_pullbackSquareComparison` to `u` composed with the
  comparison, cancels the comparison, substitutes `he`, and moves `Lτ* e` out of
  the restriction (`schemeSectionsRestrict_comp`).
- `bijective_schemeSectionsTransport_of_isIso`: along an isomorphism `φ`,
  transport is bijective. The unit of `Lφ* ⊣ Rφ_*` is then an isomorphism
  (`isIso_derivedUpperStarLowerStarAdjunction_unit_of_isIso`), so restriction is
  bijective (`bijective_schemeSectionsRestrict`), and postcomposition with an
  isomorphism is bijective (`bijective_comp_iso_hom`).

## Proof technique

The equalities are proved by explicit chains of `Eq.trans`, `congrArg` and
`Category.assoc` instances rather than by rewriting: matching a rewrite pattern
against morphisms between derived pullbacks forces costly unfolding of the
derived functors.
