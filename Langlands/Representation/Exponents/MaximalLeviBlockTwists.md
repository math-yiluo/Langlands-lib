# Twisted intertwiners between objects of an unramified-twist block

Module
`Langlands.Representation.Exponents.MaximalLeviBlockTwists`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

## Provenance

This module supports the proof of Renard, *Représentations des groupes réductifs p-adiques*
(2026), VII.1.3, Corollary (iii), printed pp.226–227 / PDF pp.232–233. There Renard says
that the geometric lemma VI.5.3 shows that the adjunction morphism `r_D i_P τ → τ` is an
isomorphism for `τ` in the block `M(M)_D`, and gives no further detail. The argument behind
this citation can be read as follows. By VI.5.3 (iii) (printed p.173 / PDF p.179, stated for
standard Levi subgroups), `r_P i_P τ` has a filtration whose successive quotients are
conjugates `wτ`. For `w ∉ M`, such a conjugate has no irreducible subquotient in the inertia
class `D`, because `w·D ≠ D`, so it does not contribute to `r_D`. This module proves the
corresponding step in the form the Lean proof uses, for the graded pieces of the geometric
lemma VI.5.1 at a double coset `P z P` with `z ∉ M(F)`: such a piece is zero or a conjugate
of `X`, and every map from it to an object of the block vanishes. The argument with
irreducible subquotients and pullbacks is internal, and it works for representations of
infinite length.
All results below are proved, and the only axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## The twist block (section `TwistBlock`, any topological group `Γ`)

- `IsTwistBy Ξ ρ σ` (for `Ξ` a subgroup of continuous characters `Γ →ₜ* ℂˣ`): there are
  `ψ ∈ Ξ` and a linear equivalence `T : ρ ≃ₗ[ℂ] σ` with
  `ψ(m) • T (ρ m x) = σ m (T x)` for all `m` and `x`.
- `InTwistBlock Ξ ρ X`: every irreducible smooth subquotient of `X` satisfies
  `IsTwistBy Ξ ρ`.

Take `Γ = M(F)` and `Ξ = Plancherel.unramifiedCharacters (fun χ => (rationalNormCharacters M χ).toMul)`.
Then `IsTwistBy Ξ ρ` and `InTwistBlock Ξ ρ` unfold to the predicates `IsTwist` and `InBlockM`
of the published `MaximalLeviBlockStatements`, with the same formulas.

Results of this section:

- `isSubquotient_trans'`: transitivity of `SmoothRep.IsSubquotient`, via
  `SmoothRep.isSubquotient_iff_representation`.
- `isSubquotient_pullback_symm_of_isSubquotient_pullback α h`: if `τ` is a subquotient of the
  pullback of `X` along a continuous automorphism `α`, then the pullback of `τ` along `α⁻¹` is a
  subquotient of `X`.
- `exists_isIrreducible_of_twisted_ne_zero α S hS h0`: let `S : X →ₗ W` be nonzero with
  `S (X (α m) y) = W m (S y)`. Then there is an irreducible `τ`, a subquotient of `W`, whose
  pullback along `α⁻¹` is a subquotient of `X`. Proof: `S` is a nonzero map of
  representations from the pullback of `X` along `α` to `W`. Apply the contrapositive of the
  published `SmoothRep.hom_eq_zero_of_no_common_irreducibleSubquotient`.
- `twisted_eq_zero_of_inTwistBlock Ξ ρ α hΞ hw hX hW S hS`. Assume that `Ξ` is stable under
  composition with `α⁻¹` (`hΞ`), and that no `χ ∈ Ξ` and linear automorphism `T` of `ρ` satisfy
  `T (ρ m x) = χ(α m) • ρ (α m) (T x)` (`hw`). Then every linear `S : X → W` between objects of
  the block with `S (X (α m) y) = W m (S y)` is zero. Proof: otherwise take `τ` from the
  previous lemma. `τ` is a twist of `ρ` by some `χ₂`, because `W` is in the block. The pullback
  of `τ` along `α⁻¹` is irreducible (`SmoothRep.isIrreducible_pullbackFunctor_obj_iff`), so it
  is a twist of `ρ` by some `χ₁`, because `X` is in the block. Composing the two linear
  equivalences gives an automorphism of `ρ` that `hw` excludes, with character `χ₁ · χ₂'⁻¹`.

## Unramified characters and automorphisms of `M` (section `Comap`)

- `unramifiedCharacterComap f hf ψ`: the pullback of an unramified character of `M(F)` along
  the point map of `f : H ⟶ M` (assumed continuous) is an unramified character of `H(F)`. The
  rational characters of `M` restrict to rational characters of `H`
  (`rationalCharacterEval_characterRestrict`). `unramifiedCharacterComap_apply` is the
  evaluation formula.
- `rationalPointsContinuousMulEquiv φ h₁ h₂`: the continuous automorphism of `M(F)` given by
  an automorphism `φ : M ≅ M` whose point maps are continuous, with the evaluation formula
  `rationalPointsContinuousMulEquiv_apply`.
- `exists_unramifiedCharacter_comp_rationalPointsContinuousMulEquiv`: for every unramified
  `χ`, the character `χ ∘ φ⁻¹` is unramified (`unramifiedCharacterComap φ.inv`). This is the
  hypothesis `hΞ` above for `α` coming from `φ`.

## Pieces of the geometric lemma (section `Pieces`)

`pieceFunctor_hom_eq_zero_of_inTwistBlock D hz ρ hw hX hW hsc f`. Setting: a represented
parabolic `P = MN` of `G`, and an intersection datum `D` of the geometric lemma for `(P, P)` at
a double coset `P z P` with `z ∉ M(F)` (`hz : z ∉ pointImage (l ≫ p)`). Assume:

- `hw`: the exclusion hypothesis of `MaximalLeviBlockStatements`, verbatim. No
  `g ∈ G(F) \ M(F)` and automorphism `φ` of `M` with `φ ≫ l ≫ p = l ≫ p ≫ Ad(g)` carry `ρ`
  to an unramified twist of itself.
- `hX`, `hW`: `X` and `W` are in the twist block of `ρ`.
- `hsc`: the Jacquet modules of `X` along all proper parabolics of `M` vanish.

Then every map `f` from the graded piece `D.pieceFunctor.obj X` to `W` is zero. Proof: the
published `subsingleton_or_exists_selfPieceEquiv` (from `hsc`) says that either the piece is
zero, or `P' = M` and there are `ψ : M ≅ M` with `ψ ≫ l ≫ p = l ≫ p ≫ Ad(z)` and a linear
equivalence `T` from the piece to `X` with `T (piece m x) = X (ψ m) (T x)`. In the second case,
`S = f ∘ T⁻¹` satisfies `S (X (ψ m) y) = W m (S y)`. `twisted_eq_zero_of_inTwistBlock` with
`α = ψ` applies, and its hypothesis `hw` follows from the target's `hw` at `g = z`. Hence
`S = 0`, and so `f = 0`.
