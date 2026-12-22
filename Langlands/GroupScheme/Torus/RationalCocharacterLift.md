# Lifting rational cocharacters along a surjection of tori, up to a multiple

Module `Langlands.GroupScheme.Torus.RationalCocharacterLift`, namespace
`Langlands.GroupScheme.RationalCocharacterLift`.

## Main result

`exists_cocharacterMapInt_eq_smul`: let `k` be a field with a unit different from `1`, let
`S` and `S̄` be tori over `k` (`IsTorus`), and let `f : S → S̄` be a homomorphism of commutative
group schemes that is surjective on `k`-points (every `t ∈ S̄(k)` is `f ∘ s` for some
`s ∈ S(k)`). Then for every `k`-rational cocharacter `ν ∈ X_*(S̄)` there are `m ∈ ℤ`, `m ≠ 0`,
and `λ ∈ X_*(S)` with `f ∘ λ = m • ν` (`RealTorusSpace.cocharacterMapInt f λ = m • ν`).

Equivalently, `X_*(S) ⊗ ℚ → X_*(S̄) ⊗ ℚ` is surjective. This is the standard fact that a
surjection of tori induces a surjection on rational cocharacters after tensoring with `ℚ`; it is
derived here from surjectivity on `k`-points alone, without using surjectivity of `f` as a
morphism of schemes. The hypothesis on `k` excludes only `k = 𝔽₂`, and it cannot be dropped:
over `𝔽₂` the map from the trivial torus to `𝔾_m` is surjective on `𝔽₂`-points, since
`𝔾_m(𝔽₂) = {1}`, but no nonzero cocharacter of `𝔾_m` lifts. (This example is a remark and is
not formalized here.)

## Proof

All work happens over a finite Galois extension `E/k` splitting both tori, supplied by
`IsTorus.commonFiniteGaloisSplitting`; write `Γ = Gal(E/k)` and `S_E`, `S̄_E` for the base
changes.

1. `exists_prod_galois_ne_one`: some `y ∈ Eˣ` has `∏_{σ∈Γ} σ(y) ≠ 1`. For finite `k` the norm
   `E → k` is surjective (`FiniteField.norm_surjective`) and hits a unit `c ≠ 1`; for infinite
   `k` take `y = c ∈ k` with `c` not an `|Γ|`-th root of unity, so that the product is
   `c^{|Γ|} ≠ 1`.
2. `normCharacter`: for `y ∈ Eˣ` and `ν₀ ∈ X_*(S̄_E)`, the map
   `χ ↦ ∏_σ σ(y)^{⟨χ, σν₀⟩}` is a homomorphism `X^*(S̄_E) → Eˣ`, and
   `normCharacter_galois` shows it is Galois-equivariant.
3. `eq_zero_of_invariant_of_comp_eq_zero`: a Galois-invariant character `a` of `S̄_E` with
   `a ∘ f_E = 0` is zero. Otherwise write `a = d • a₀` with `⟨a₀, ν₀⟩ = 1`
   (`exists_primitive_of_ne_zero`, from the perfect pairing of a split torus). Galois descent
   of character values (`torusEquivariantCharacterValueDescent`) turns the equivariant
   homomorphism of step 2 into a point `h ∈ S̄(k)`; lift it to `s ∈ S(k)`. Evaluating `a₀` at
   `h = f(s)` gives `1` since `a₀ ∘ f_E = 0`, while by construction it gives
   `∏_σ σ(y)^{⟨a₀, σν₀⟩} = ∏_σ σ(y)^{⟨a₀, ν₀⟩} = ∏_σ σ(y) ≠ 1`, using invariance of `a₀`.
4. `latticePairing_baseChange_eq_zero`: if `a ∘ f_E = 0` then `⟨a, ν_E⟩ = 0` for the base change
   `ν_E` of `ν ∈ X_*(S̄)`. Apply step 3 to `Σ_σ σa`, which is invariant and killed by `f_E`; then
   `0 = ⟨Σ_σ σa, ν_E⟩ = |Γ| ⟨a, ν_E⟩` since `ν_E` is Galois-invariant.
5. `exists_cocharacterMapInt_eq_smul_of_split`: by step 4 the functional `⟨-, ν_E⟩` on
   `X^*(S̄_E)` factors through the image of the pullback `f_E^* : X^*(S̄_E) → X^*(S_E)`
   (`characterPullback`). `exists_extension_smul` extends `m` times it to all of `X^*(S_E)`
   (Baer's criterion for `ℚ`, then clearing the denominators on a finite generating set). The
   perfect pairing of `S_E` gives `λ₁ ∈ X_*(S_E)` with `f_E ∘ λ₁ = m • ν_E`. The Galois sum
   `Σ_σ σλ₁` is invariant, maps to `(|Γ| m) • ν_E`, and descends to `λ ∈ X_*(S)`
   (`cocharacterLattice.descend`); injectivity of base change on cocharacters
   (`cocharacterLattice.algebraBaseChange_injective`) gives `f ∘ λ = (|Γ| m) • ν`.

The helper lemmas `rationalBaseChangePoint_comp`, `latticePairing_cocharacterMapInt_left` and
`baseChange_cocharacterMapInt` record naturality of base-changed points, the adjunction
`⟨χ, f ∘ ν⟩ = ⟨χ ∘ f, ν⟩`, and compatibility of base change with `cocharacterMapInt`.

## Also in this module

`torsionFree_cocharacterLattice`: the cocharacter lattice of a torus over a field is
torsion-free, since it embeds by base change into the cocharacter lattice of a split torus.
