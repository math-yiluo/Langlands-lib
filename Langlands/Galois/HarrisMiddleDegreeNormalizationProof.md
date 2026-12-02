# The arithmetic normalization of a middle-degree multiplicity space

Module `Langlands.Galois.HarrisMiddleDegreeNormalizationProof`, namespace
`Langlands.GaloisRepresentation`. It proves `HarrisMiddleDegreeNormalizationStatement` of
[`HarrisMiddleDegreeNormalizationStatement`](HarrisMiddleDegreeNormalizationStatement.md)
at its published universe parameters and with no added hypothesis.

```lean
theorem harrisMiddleDegreeNormalization :
    HarrisMiddleDegreeNormalizationStatement.{uV, uW, uA}
```

The statement, as published: for a CM field `E` with compact adele quotient, a cuspidal
class `c` of `GL_{r+1}` over `E` with a spectrum `s`, a number field `K` with `j : K → ℂ`,
an algebraic Hecke character `μ` of `E`, a prime `ℓ` with `ιℓ : ℂ ≅ ℚ̄_ℓ`, a finite place
`λ` of `K` with a continuous `f : K_λ → ℚ̄_ℓ` agreeing with `ιℓ ∘ j` on `K`, `a > 0` and
`W : Objects E K_λ` (carrier universe `uA`) whose Euler polynomial at almost every
`w ∉ s.exceptional` is the reverse of the image of `P^a` in `K_λ[X]` for some `P ∈ K[X]`
whose roots under `j` are the numbers `q_w^{r/2} μ_w(ϖ) tᵢ` for every uniformizer `ϖ` of
`E_w`, there is `R : Objects E ℚ̄_ℓ` (carrier universe `uV`) of dimension `a (r + 1)` with
`IsClozelAssociatedAt.{0, 0, uV, uW} c ιℓ R a`: at almost every place its Euler polynomial
is `ιℓ((∏ᵢ (1 − q_w^{r/2} tᵢ X))^a)`.

## Proof

The theorem is the reduction applied to the coefficient extension:

```lean
harrisMiddleDegreeNormalizationReduction.{uV, uW, uA}
  galoisCoefficientExtension.{0, 0, 0, uA, uV}
```

- `harrisMiddleDegreeNormalizationReduction`
  ([`HarrisMiddleDegreeNormalizationReductionProof`](HarrisMiddleDegreeNormalizationReductionProof.md))
  proves `HarrisMiddleDegreeNormalizationReductionStatement.{uV, uW, uA}`, that is
  `GaloisCoefficientExtensionStatement.{0, 0, 0, uA, uV} →
  HarrisMiddleDegreeNormalizationStatement.{uV, uW, uA}`: extend the coefficients of `W`
  along `f`, then twist by the inverse `ℓ`-adic avatar of `μ`.
- `galoisCoefficientExtension`
  ([`GaloisCoefficientExtensionProof`](GaloisCoefficientExtensionProof.md)) proves
  `GaloisCoefficientExtensionStatement` at all universes, here at `0, 0, 0, uA, uV`: base
  field `E`, source and target coefficient fields `K_λ` and `ℚ̄_ℓ` in `Type`, source carrier
  in `uA` and target carrier in `max 0 uV = uV`.

Lean reports that `harrisMiddleDegreeNormalization` depends on the axioms `propext`,
`Classical.choice` and `Quot.sound` only.

## Sources

The argument follows Clozel, *Représentations galoisiennes associées aux représentations
automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), printed pp. 141–142; the
comparison is on the page of the reduction and on the statement page.
