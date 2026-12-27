# The quotient of a torus cut out by a Galois-stable lattice of characters

Module `Langlands.Endoscopy.Rigid.CharacterQuotientTorus`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6 (second assertion), pp. 604–606, uses the quotient torus `(T₁ × T₂)/Z` of a
product of maximal tori by the antidiagonally embedded centre. The construction here supplies such
quotients through the anti-equivalence between tori over `F` and Galois lattices: a torus `V` is
determined by its cocharacter lattice `X_*(V_K)` with its Galois action. The results are derived;
none is a numbered statement of the source.

## Setting

`F` is a field, `K` a separable closure of `F` (`IsSepClosure F K`), `B` a torus over `F`, and
`L ⊆ X^*(B_K)` a submodule of the character lattice of `B_K = baseChanged F K B` that is stable
under the Galois action `characterLattice.galoisRepresentation F K B` (hypothesis `hL`).

## Contents

- `characterSubrepresentation B L hL`: the Galois representation on `L` obtained by restricting
  the action on `X^*(B_K)`; `characterSubrepresentation_apply` states that it is the restriction.
- `characterRestriction B L : X_*(B_K) →ₗ[ℤ] Hom(L, ℤ)`, `ν ↦ (χ ↦ ⟨χ, ν⟩)`, the restriction to `L`
  of the pairing `latticePairing` (`characterRestriction_apply`).
- `characterRestriction_galois`: `characterRestriction` intertwines the Galois action on
  cocharacters with the dual (contragredient) representation of `characterSubrepresentation` on
  `Hom(L, ℤ)`. Proof: `⟨χ, σν⟩ = ⟨σ⁻¹χ, ν⟩` (`latticePairing_galoisRepresentation_right`).
- `characterSubmodule_free_finite`: if `B_K` is split, `L` is free of finite rank (a finitely
  generated torsion-free module over `ℤ`, as a submodule of the free module `X^*(B_K)` of finite
  rank).
- `characterSubrepresentation_isOpen_ker`: if `B_K` is split, the dual representation on
  `Hom(L, ℤ)` has open kernel: by `torusLatticeGaloisContinuity` some finite subextension `E`
  is such that every automorphism fixing `E` acts trivially on `X^*(B_K)`, and the fixing
  subgroup of `E` is open.
- `exists_characterQuotient B hB L hL` (**the quotient torus**): for a torus `B` there are a torus
  `V` over `F`, an additive isomorphism `e : Hom(L, ℤ) ≃ X_*(V_K)` carrying the dual
  representation to the Galois action on `X_*(V_K)`, and a homomorphism `p : B ⟶ V` with
  `p_*(ν) = e(characterRestriction B L ν)` for all `ν ∈ X_*(B_K)`. Proof: the lattice `Hom(L, ℤ)` is
  realized as the cocharacter lattice of a torus `V` by `torusGaloisCocharacterRealization` (applied
  with the zero map to `X_*(B_K)`), and the equivariant map `e ∘ characterRestriction` comes from a
  homomorphism `B ⟶ V` by `exists_hom_of_latticeMap`.
- `characterQuotient_pullback_mem`: for such `p` and `e`, every character `ψ` of `V_K` pulls back
  into `L`: `p_K ≫ ψ ∈ L`. Proof: `L` is reflexive, so the functional `f ↦ ⟨ψ, e f⟩` on
  `Hom(L, ℤ)` is evaluation at some `χ ∈ L`; then `⟨p_K ≫ ψ, ν⟩ = ⟨ψ, p_* ν⟩ = ⟨χ, ν⟩` for every
  cocharacter `ν`, and the pairing on the split torus `B_K` is perfect
  (`IsSplitTorus.isPerfPair_latticePairing`).
- `characterQuotient_apply_eq_one`: if moreover `V` is a torus, `p` kills every `K`-point `a` of
  `B` (an element of `affinePoints B.toGrp (CommAlgCat.of F K)`) at which every character in `L`
  takes the value `1`; a character `χ` is evaluated at the rational point
  `(basePointsEquiv F K B).symm a` of `B_K` corresponding to `a`, by
  `rationalCharacterEval ((rationalCharacters.equivCharacterLattice _).symm χ)`.
  Proof: the image of `a` is a `K`-point of the split torus `V_K` (via
  `GaloisPointComparison.baseChangeCoeffEquiv_map`) on which every character is trivial, by
  `characterQuotient_pullback_mem`; such a point is `1` by
  `IsSplitTorus.eq_one_of_characterEval_eq_one`.

## The quotient by a Galois-stable set of points

Section `PointAnnihilator` specializes the construction to the lattice cut out by a set `A` of
`K`-points of `B`.

- `pointAnnihilator B A`: the submodule of `X^*(B_K)` of characters `χ` with value `1` at every
  `a ∈ A`, evaluated as in `characterQuotient_apply_eq_one`; `mem_pointAnnihilator` unfolds the
  membership. In the definition the base change `B_K` is written
  `(CommGroupScheme.baseChange (algebraBaseMap F K)).obj B`, the form used in the statement of
  `characterLattice.galoisRepresentation` (the abbreviation `baseChanged F K B` unfolds to it).
- `symm_apply_eq_rationalConjugate B σ a`: the rational point of `B_K` corresponding to `a` is the
  Galois conjugate `GaloisPointComparison.rationalConjugate F K B.toGrp σ` of the one corresponding to
  `σ⁻¹ • a`. Proof: apply `basePointsEquiv F K B` and use
  `GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate`.
- `rationalCharacterEval_galoisRepresentation_eq_one`: if `χ` has value `1` at the point
  corresponding to `σ⁻¹ • a`, then its translate `σ · χ` has value `1` at the point corresponding to
  `a`. Proof: `GaloisPointComparison.rationalCharacterEval_galois` gives
  `(σ · χ)(σ(x)) = σ(χ(x))`, applied at the point `x` corresponding to `σ⁻¹ • a`, together with
  `symm_apply_eq_rationalConjugate`.
- `pointAnnihilator_galois B A hA`: if `A` is stable under the Galois action on `K`-points
  (`hA : ∀ σ, ∀ a ∈ A, σ • a ∈ A`), then `pointAnnihilator B A` is stable under
  `characterLattice.galoisRepresentation F K B`; this is the previous item applied to `σ⁻¹ • a ∈ A`.
- `exists_pointQuotient B hB A hA` (**the quotient torus killing `A`**): for a torus `B` and a
  Galois-stable `A`, `exists_characterQuotient` applied to `L = pointAnnihilator B A` gives a torus
  `V`, a homomorphism `p : B ⟶ V` and `e : Hom(L, ℤ) ≃+ X_*(V_K)` with the same Galois compatibility
  and the same description of `p_*`, and in addition `p` maps every `a ∈ A` to `1`
  (`affinePointsTarget B.toGrp (CommGroupScheme.groupHom p) (CommAlgCat.of F K) a = 1`), by
  `characterQuotient_apply_eq_one`.

## Use

`p : B → V` from `exists_pointQuotient` is a homomorphism of tori over `F` that kills the
Galois-stable set `A`. In the proof of Kaletha's Proposition 5.6 it is applied with
`B = S₁ × S₂` and `A` the antidiagonally embedded centre.
