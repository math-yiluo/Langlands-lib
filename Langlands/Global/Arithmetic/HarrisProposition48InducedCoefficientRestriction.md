# Restriction to `D` of the induced representation with general coefficients

Module `Langlands.Global.Arithmetic.HarrisProposition48InducedCoefficientRestriction`, namespace
`Langlands.Global.Harris.Proposition48Problem`. The notation follows
`Langlands.Global.Arithmetic.HarrisProposition48SingletonMonomialProof`. `Q` is a
Proposition 4.8 problem with `L/E` and `D/E` normal, `D` has a single Mackey double coset,
`M = Q.mackeyField D 1` is the compositum `D · E'`, and `e`, `eD`, `eM`, `ej` are embeddings
of algebraic closures over `E`, `E`, `D` and `E'`.

## The statement

`pullbackAlongClosure_inducedObject_spec`. Let `ψ` be a compatible `λ`-adic realization of
`ξ · ‖·‖^{b/2}` on `E'` with respect to `ι : L → ℂ`, for some `b`. Let `ξ` be relatively
regular and conjugate-inverse. Let `f : L_λ → C` be a continuous ring homomorphism into a
topological field, and `χ = mapCoefficients f hf (ψ λ)`. Then the restriction along `eD` of
`HeckeInduction.inducedObject e χ`:

- is irreducible;
- has scalar endomorphisms;
- is equivalent to `HeckeInduction.inducedObject eM (χ ∘ restrictionAlongClosure ej)`.

This is `pullbackAlongClosure_induced_spec` of the singleton proof, with coefficients in an
arbitrary topological field `C` in place of `L_λ`.

## The proof

Let `H` and `S` be the images of the absolute Galois groups of `E'` and `M`, `r_D` the
restriction along `eD`, and `x = mackeyElement e eD eM ej`.

- Conjugation by `x` maps `r_D(S)` into `H` (`mackeyElement_conj`); this defines `κ : S → H`.
  Conversely, an element that `x` conjugates into `H` lies in `S` (`mem_range_of_conj_mem` with
  `mackeyField_algHom_ext`).
- The single double coset gives `Gal(Ē/E) = H · x · r_D(Gal(D̄/D))`
  (`exists_mul_of_card_mackeyIndex_eq_one`, `exists_mul_of_galois_mul`,
  `exists_mul_mul_of_mul_cover`).
- `restrictInduceEquivOfOneCoset` and `restrictTwistLineEquiv` identify the restriction of the
  induced representation with the representation of `Gal(D̄/D)` induced from `φ ∘ κ`, where `φ`
  is the descended character of `χ`. On the image of `Gal(M̄/M)` this character is
  `χ ∘ restrictionAlongClosure ej`.
- Irreducibility and scalar endomorphisms come from `induce_twist_irreducible_scalar_of_separation`,
  applied with the normal subgroup given by the image of the absolute Galois group of `L`
  (`range_restrictionAlongClosure_closureThroughM_normal`, `range_closureThroughM_le`).
  Separation: suppose the conjugates of `φ ∘ κ` by two coset representatives `x'`, `y'` agree on
  this subgroup. Since `f` is injective, so is `Units.map f`, and therefore the `λ`-adic
  character `ψ λ` is invariant under transport of conjugation by `y' * x'⁻¹`
  (`transportConj`). `mem_range_of_transportConj_invariant`, which uses that `ξ` is relatively
  regular and conjugate-inverse, then gives `y' * x'⁻¹ ∈ S`. So the right cosets of `x'` and
  `y'` agree.
- The equivalence with `inducedObject eM (χ ∘ r_{ej})` is the chain above followed by
  `twistLineEquivOfEq`, since `φ ∘ κ` equals the descended character of `χ ∘ r_{ej}`
  (`descendedCharacter_comp_rangeRestrict`).
