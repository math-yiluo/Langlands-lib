# Descent data of derived pullbacks at a point

The module `Langlands.Correspondence.Laumon.UnramifiedStrictLineCoherence` computes, over
variable schemes, the pullback to a point of the endomorphism of the unit that a trivialized
descent datum of a derived pullback induces on a special fibre. It is the coherence part of the
proof of `UnramifiedStrictLineReductionStatement` in
`Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionProof`, where it is applied to
`specialBaseLineActionScalar` of the strict charts (Laumon (1987), (2.5.2), printed p. 165).
All declarations are in the namespace `Langlands.Henniart.Laumon.UnramifiedStrictLine`.

Notation: `L(a)^*` is the derived pullback `L((a)^*⟦Λ⟧)` along a morphism of schemes `a`, for a
commutative condensed ring `Λ`; `𝟙` is the unit of the derived category of `Λ`-module objects;
`ε_a` is the unit comparison `Functor.Monoidal.εIso L(a)^* : 𝟙 ≅ La^* 𝟙`; `C(h)` is the
composition isomorphism `leftDerivedUpperStarCompOfEq Λ h : L(pq)^* ≅ Lq^* ⋙ Lp^*` for
`h : p ≫ q = pq`; `Ψ(sq)` is `pullbackSquareComparison Λ sq` for a commutative square `sq`.

## The situation

The schemes and maps are

- `q : C ⟶ X` and an endomorphism `m` of `C` with `hg : m ≫ q = q`;
- `i : Z ⟶ C` and an endomorphism `s` of `Z` with a commutative square `sqi : i ≫ m = s ≫ i`;
- a point `x : P ⟶ Z` and an endomorphism `τ` of `P` with `sqx : x ≫ s = τ ≫ x`;
- `c : X ⟶ B` and `a : P ⟶ B` with `hac : (x ≫ (i ≫ q)) ≫ c = a`, and `hτa : τ ≫ a = a`;
- a complex `W₀` on `B` and a trivialization `t : Lq^* Lc^* W₀ ≅ 𝟙`.

The endomorphism of the unit on `Z` is

`S = ε_s ≫ Ls^*(ε_i ≫ Li^* t⁻¹) ≫ Ψ(sqi) ≫ Li^*(C(hg)⁻¹) ≫ Li^* t ≫ ε_i⁻¹`,

the descent datum `Lm^* Lq^* V ⟶ Lq^* V` of `V = Lc^* W₀` along `m`, restricted to `Z` and
carried to the unit by `t`. For `specialBaseLineActionScalar`, `C` is a strict chart, `Z` its
special fibre, `m` and `s` the Galois actions on the chart and on its special fibre, and `x` the
lift of a rational point.

## Abstract lemmas

The section `Abstract` proves identities of composites in arbitrary categories, with the functors
and natural isomorphisms as variables; the concrete lemmas below instantiate them, so that every
instantiation is a syntactic match.

- `inv_comp_inv_eq`, `comp_eq_of_eq_comp`, `eq_comp_of_comp_eq`: rearrangements of equations
  between composites of isomorphisms.
- `descent_transport`: replacing a descent datum `k` by `(F.map a ≫ k') ≫ a'` inside a
  composite `u ≫ F.map Ti ≫ k ≫ Th`.
- `descent_square`: the pullback comparison of a square, composed with the inverse composition
  isomorphism of `La^*` along the endomorphism, written through composition isomorphisms only.
- `descent_pullback`: a descent datum carried to the unit, pulled back along `Lx`, is the descent
  datum of the composite for the lifted endomorphism, carried to the unit by the composite
  trivialization.
- `unit_square_iso`: the unit comparisons along a commutative square, given the formula of the
  pullback comparison on the unit.
- `nonempty_iso_unit`: if `Hq ≅ F ⋙ P` and `Hq ≅ K ⋙ G` with `G` monoidal and `K W ≅ 𝟙`, then
  `P (F W) ≅ 𝟙`.
- `map_rightUnitor_conj`: a monoidal functor `F` sends the right-unit conjugate
  `ρ⁻¹ ≫ K ◁ S ≫ ρ` of an endomorphism `S` of the unit to the right-unit conjugate of
  `ε ≫ F S ≫ ε⁻¹`.

## Composition isomorphisms and pullback comparisons

- `leftDerivedUpperStarCompOfEq_hom_app_eqToHom`: `C(w)` is `eqToHom` followed by `leftDerivedUpperStarComp`.
- `leftDerivedUpperStarCompOfEq_hom_app_assoc` and `compOfEq_assoc_inv`: associativity of the composition isomorphisms
  `C(h)` for any factorizations, from `leftDerivedUpperStarComp_assoc_app`.
- `pullbackSquareComparison_hom_app_eq`: `Ψ(sq)` is the inverse composition isomorphism of one
  composite followed by the composition isomorphism of the other, from
  `pullbackSquareComparison_hom_app_comp_compOfEq_inv` (module
  `Langlands.Correspondence.Laumon.DerivedPullbackCoherence`).
- `transport_comp`: for `V = Lc^* V₀`, the descent datum of `a` carried to the unit by `T` equals
  the descent datum of `a ≫ c` carried to the unit by the composite of `T` with the composition
  isomorphism.
- `pullbackSquareComparison_comp_compOfEq`: the descent datum of `a` pulled back along `y` is the
  descent datum of `y ≫ a`, for a square `y ≫ m = m' ≫ y`.

## The point

- `point_unit_square_core`: the unit comparisons along the square `sqx` satisfy
  `ε_x ≫ Lx^* ε_s = ε_τ ≫ Lτ^* ε_x ≫ Ψ(sqx)`, from `pullbackSquareComparison_hom_app_unit`; the
  unit comparisons and `Ψ(sqx)` enter as variables under their defining equations.
- `exists_point_actionScalar_core`: there is a trivialization `T : La^* W₀ ≅ 𝟙` with
  `ε_x ≫ Lx^* S ≫ ε_x⁻¹ = pullbackTransportScalar Λ hτa T`. The trivialization `T` is the
  composite of the composition isomorphisms along `hac`, `x ≫ (i ≫ q)` and `i ≫ q`, of `t` and of
  the unit comparisons. The proof combines `descent_pullback` (with the square `sqi`, the
  composite square of `sqx` and `sqi`, and `point_unit_square_core`) with `transport_comp`.
- `homology_point_descent_eq_smul`: let the point be `x : Spec F ⟶ Z` for a commutative ring `F`,
  and let `ψi` and `cg` be variables with `Ψ(sqi) = ψi` and `C(hg) = cg`. Suppose that for every
  trivialization `T : La^* W₀ ≅ 𝟙` the endomorphism `pullbackTransportScalar Λ hτa T`
  multiplies the degree-zero stalk cohomology (`pointComplexMap`) by a constant `c₀ ∈ Γ Λ`. Then,
  given `PointUnitScalarStatement`, for every complex `K` on `Z` and every `n`, the pullback along
  `x` of the right-unit conjugate `ρ⁻¹ ≫ K ◁ S ≫ ρ` (with `ψi`, `cg` in `S`) multiplies the
  `n`-th stalk cohomology by `c₀`. Proof: substitute `ψi` and `cg`, take `T` from
  `exists_point_actionScalar_core`, rewrite the pullback by `map_rightUnitor_conj`, and apply
  `PointUnitScalarStatement` to the complex `Lx^* K`.

The variables `ψi` and `cg` let the lemma apply to a goal in which `pullbackSquareComparison`
and `leftDerivedUpperStarCompOfEq` have been replaced by variables (the tactic `generalize_app`
of `Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction`).
