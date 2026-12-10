# Coefficient presentations of complete discrete valuation rings

The module `Langlands.Geometry.CoefficientPresentationExistence` proves
`Langlands.Geometry.EtaleSmoothProperPurity.CoefficientPresentationExistenceStatement` (module
`Langlands.Geometry.EtaleSmoothProperPurityInputs`) by the theorem
`Langlands.Geometry.EtaleSmoothProperPurity.coefficientPresentationExistence`.

## The statement

Let `𝒪` be a commutative domain which is a discrete valuation ring of characteristic zero,
complete for its maximal ideal `𝔪` (`IsAdicComplete (maximalIdeal 𝒪) 𝒪`), with finite residue
field. Let `K` be a fraction field of `𝒪` and `ℓ` a prime equal to the characteristic of the
residue field. Then there is a `CoefficientPresentation ℓ 𝒪 K` (module
`Langlands.Geometry.LambdaAdicRealization`), that is:

- a finite extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ = PadicAlgCl ℓ` (`stage`);
- a ring isomorphism `𝒪 ≃+* PadicAlgCl.integers ℓ E` onto the ring of integers of `E`, the
  elements of absolute value at most `1` (`integerEquiv`);
- a ring isomorphism `K ≃+* E` (`fieldEquiv`);
- such that the two isomorphisms are compatible with `𝒪 → K` and `PadicAlgCl.integers ℓ E → E`
  (`commutes`).

In words: `K` is a finite extension of `ℚ_ℓ`, it embeds into `ℚ̄_ℓ`, and the embedding carries `𝒪`
onto the ring of integers of the image. This is standard. See Serre, *Local Fields* (1979),
Chapter II, §5, *Structure of complete discrete valuation rings II: unequal characteristic case*,
where such a ring is shown to be a finite free module over the Witt vectors of its residue field,
and Chapter II, §2, *Extensions of a complete field*, for the uniqueness of the extension of
an absolute value. The Lean proof does not use Witt vectors or the uniqueness of extensions; it
follows the steps below.

## The proof

All declarations except the last are in the namespace
`Langlands.Geometry.CoefficientPresentationExistence`. Throughout, `hℓ : ℓ = ringChar
(ResidueField 𝒪)`.

**Arithmetic of `ℓ` in `𝒪`.**

- `natCast_ne_zero`: `(ℓ : 𝒪) ≠ 0`, as `𝒪` has characteristic zero.
- `natCast_mem_maximalIdeal`: `(ℓ : 𝒪) ∈ 𝔪`, since its residue is the characteristic of the
  residue field.
- `exists_associated_pow`: for a uniformizer `ϖ`, `ℓ` is associated to `ϖ ^ e` with `e ≠ 0`.
- `dvd_pow_of_ne_zero`: every nonzero `b` divides some `ℓ ^ n` (if `b ~ ϖ ^ k`, then
  `b ∣ ϖ ^ (e k) ~ ℓ ^ k`).
- `exists_pow_dvd_of_mem_maximalIdeal`: for `m ∈ 𝔪`, `ℓ ∣ m ^ e` for some `e ≠ 0`.
- `finite_quotient_span`: `𝒪 / ℓ𝒪` is finite, because `ℓ𝒪 = 𝔪 ^ e` and the quotients
  `𝒪 / 𝔪 ^ e` of a noetherian local ring with finite residue field are finite.

**The map `ℤ_ℓ → 𝒪`.**

- `ringChar_quotient_dvd`: the characteristic of `𝒪 / 𝔪 ^ n` divides `ℓ ^ n`, since `ℓ ^ n ∈ 𝔪 ^ n`.
- `padicIntToQuotient n : ℤ_[ℓ] →+* 𝒪 ⧸ 𝔪 ^ n` is `PadicInt.toZModPow n` followed by the cast
  `ZMod (ℓ ^ n) → 𝒪 ⧸ 𝔪 ^ n`. `padicIntToQuotient_compat`: these maps are compatible with the
  projections, because a ring homomorphism out of `ZMod (ℓ ^ n)` is unique.
- `padicIntHom : ℤ_[ℓ] →+* 𝒪` is their limit, `IsAdicComplete.liftRingHom`.
- `padicIntHom_injective`: a nonzero `x` is `u ℓ ^ v` with `u` a unit (`PadicInt.unitCoeff_spec`),
  and its image `φ(u) ℓ ^ v` is nonzero.
- `padicIntHom_finite`: `𝒪`, with the `ℤ_ℓ`-module structure given by `padicIntHom`, is finitely
  generated. This is `Langlands.Algebra.finite_of_padicInt_of_addEquiv` (the complete form of
  Nakayama's lemma, Matsumura, *Commutative Ring Theory*, Theorem 8.4). Its two hypotheses hold:
  an element divisible by every `ℓ ^ n` lies in every `𝔪 ^ n` and is zero (`𝒪` is `𝔪`-adically
  separated), and `𝒪` is covered by finitely many classes modulo `ℓ`
  (`Langlands.Algebra.exists_finite_cover_of_ker` applied to `𝒪 → 𝒪 / ℓ𝒪`).

**A valuation bound.** For a field `E` with `Algebra E (PadicAlgCl ℓ)` and `Algebra ℚ_[ℓ] E`
forming a scalar tower, with the valuation `PadicAlgCl.valuationOfAlgebra ℓ E` (the absolute value
of `ℚ̄_ℓ` restricted to `E`):

- `valuationOfAlgebra_padicInt_le_one`: an `ℓ`-adic integer has valuation at most `1` in `E`.
- `valuationOfAlgebra_le_one_of_eval₂`: a root `y ∈ E` of a monic polynomial over `ℤ_ℓ` has
  valuation at most `1`. If `v y > 1`, the leading term `yⁿ` has valuation strictly larger than
  every other term, so the sum cannot vanish. The argument is the one of Mathlib's
  `Valuation.Integers.isIntegral_iff_v_le_one`.

**The field.**

- `padicToField : ℚ_[ℓ] →+* K` is the extension of the injective map `ℤ_ℓ → 𝒪 → K` to the
  fraction field `ℚ_ℓ` of `ℤ_ℓ` (`IsFractionRing.lift`). `padicToField_algebraMap`: it restricts to
  `ℤ_ℓ → 𝒪 → K`.
- `finiteDimensional`: with this algebra structure, `K` is finite-dimensional over `ℚ_ℓ`. If
  `s` generates `𝒪` over `ℤ_ℓ`, the image of `s` spans `K` over `ℚ_ℓ`. Indeed, write `x = a / b`
  and choose `c` with `b c = ℓ ^ n` (`dvd_pow_of_ne_zero`). Then `x = ℓ ^ (-n) · (a c)`, and the
  image of `a c` lies in the `ℚ_ℓ`-span of the image of `s`.

**The presentation.** `exists_coefficientPresentation` (with `Finite (ResidueField 𝒪)`) gives
`Nonempty (CoefficientPresentation ℓ 𝒪 K)`:

1. `K` is algebraic over `ℚ_ℓ`, so there is a `ℚ_ℓ`-algebra embedding `σ : K → ℚ̄_ℓ`
   (`IsAlgClosed.lift`). Its image `E = σ.fieldRange` is finite-dimensional over `ℚ_ℓ`, and
   `eK : K ≃ₐ[ℚ_ℓ] E` is `AlgEquiv.ofInjectiveField σ`.
2. Let `G : 𝒪 → E` be `a ↦ eK a`. On `ℤ_ℓ`, `G` agrees with `ℤ_ℓ → ℚ_ℓ → E`. Every `a ∈ 𝒪` is a
   root of a monic polynomial over `ℤ_ℓ` (`RingHom.IsIntegral.of_finite`), so `G a` has valuation
   at most `1`, by `valuationOfAlgebra_le_one_of_eval₂`. Hence `G` corestricts to
   `ψ : 𝒪 → PadicAlgCl.integers ℓ E`, which is injective.
3. `ψ` is surjective. Let `eK z` be an integer of `E`. As `𝒪` is a valuation ring, either `z ∈ 𝒪`,
   or `z⁻¹` is the image of some `m ∈ 𝒪`. In the second case assume `z ≠ 0` (else `z = 0 ∈ 𝒪`). If
   `m` is a unit, `z` is the image of `m⁻¹`. Otherwise `m ∈ 𝔪`, so `m ^ e = ℓ c` with `c ∈ 𝒪`. Then
   `v(G m) · v(eK z) = 1` and `v(eK z) ≤ 1` force `v(G m) ≥ 1`. But
   `v(G m) ^ e = v(ℓ) v(G c) ≤ v(ℓ) = ‖ℓ‖ < 1` (`Padic.norm_p_lt_one`), a contradiction.
4. The presentation is `stage = ⟨E, _⟩`, `integerEquiv = RingEquiv.ofBijective ψ`,
   `fieldEquiv = eK`; `commutes` holds by definition of `ψ`.

`Langlands.Geometry.EtaleSmoothProperPurity.coefficientPresentationExistence` introduces the
hypotheses of the statement and applies `exists_coefficientPresentation`.

The module uses no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
