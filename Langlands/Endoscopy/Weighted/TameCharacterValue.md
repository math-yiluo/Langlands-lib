# Character values of points built from cocharacters

Let `T` be a commutative group scheme over a field `F` with separable closure `Ω`.
For a character `χ` of `T_Ω` and a point `t ∈ T(Ω)`, `geometricValue χ t ∈ Ωˣ`
is the value `χ(t)`. The module records how these values behave on the points
that the Library builds from cocharacters and on Galois conjugates of points.

- Multiplicativity: `χ(t t') = χ(t) χ(t')` and `χ(1) = 1`, so evaluation at `χ`
  is a monoid homomorphism `T(Ω) → Ωˣ`.
- Points from cocharacters: for a cocharacter `ν` of `T_Ω` and `x ∈ Ωˣ`, the
  point `ν(x)` is `coefficientEvaluation F Ω T (x ⊗ ν)`, and
  `χ(ν(x)) = x ^ ⟨χ, ν⟩`, where `⟨χ, ν⟩ ∈ ℤ` is the pairing of characters and
  cocharacters (`latticePairing`): the composite `χ ∘ ν` is the endomorphism
  `z ↦ z ^ ⟨χ, ν⟩` of the multiplicative group. Consequently, for finitely many
  pairs `(xᵢ, νᵢ)`, `χ(∏ νᵢ(xᵢ)) = ∏ xᵢ ^ ⟨χ, νᵢ⟩`.
- Galois conjugation: for `σ ∈ Gal(Ω/F)`, `χ(σ t) = σ((σ⁻¹ χ)(t))`, where
  `σ⁻¹ χ` is the Galois action on characters
  (`characterLattice.galoisRepresentation`). This is the usual compatibility of
  the Galois action on `T(Ω)` with the action on characters, `(σχ)(σt) = σ(χ(t))`,
  applied to the character `σ⁻¹ χ`.

## Lean

- `geometricValue_mul`, `geometricValue_one`: multiplicativity.
- `geometricValueHom χ`: evaluation at `χ` as a monoid homomorphism, with
  `geometricValueHom_apply`.
- `geometricValue_coefficientEvaluation_tmul T χ x ν`:
  `χ(ν(x)) = x ^ ⟨χ, ν⟩`.
- `geometricValue_coefficientEvaluation_sum T χ s x ν`: the same for a finite sum
  `∑_{i ∈ s} xᵢ ⊗ νᵢ`, giving `∏_{i ∈ s} xᵢ ^ ⟨χ, νᵢ⟩`.
- `geometricValue_smul σ χ t`: `χ(σ t) = σ((σ⁻¹ χ)(t))` in `Ω`.

## Proof notes

Multiplicativity unfolds `geometricValue` to `Lie.characterValue` after the
base-change identification `Lie.affineBaseChangeEquiv`, which is multiplicative,
and uses that composing with the group homomorphism `χ` respects products and the
identity (`MonObj.mul_comp`, `MonObj.one_comp`).

For `χ(ν(x))`, let `s` be the point of `T_Ω` corresponding to `ν(x)` and `p` the
point of the multiplicative group corresponding to `x` (`unitsPointEquiv`).
The description of `coefficientEvaluation` on pure tensors
(`coefficientEvaluation_tmul_left`) shows that `s` and `p` followed by `ν` have the
same first projection to `T`; their projections to `Spec Ω` agree too, since both
are points over `Ω` and the structure map of `Ω` over itself is the identity.
Hence `s = ν ∘ p` as morphisms into the fibre product. Then `χ(ν(x))` is the
value of `χ ∘ ν` at `p`, and `χ ∘ ν` is the power map with exponent `⟨χ, ν⟩`
(`latticePairing_apply`, `gmEndEquiv_symm_comp`, `comp_groupHom_comp`). The
finite-sum version follows by applying the monoid homomorphism
`geometricValueHom χ` to the product.

The Galois formula writes `t` as the image of a point `s` under
`Lie.affineBaseChangeEquiv`. The Galois action `σ • t` corresponds to the inverse
conjugate of `s` by `σ⁻¹`
(`EquivariantCharacterValueDescent.affineBaseChangeEquiv_inverseConjugate`), and
`EquivariantCharacterValueDescent.characterValue_inverseConjugate` gives the value
of `χ` at that conjugate as `σ` applied to the value of `σ⁻¹ χ` at `s`.
