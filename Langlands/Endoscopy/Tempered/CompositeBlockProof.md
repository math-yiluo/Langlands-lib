# Transport of the composite identity to the Whittaker normalization

`Langlands.Endoscopy.Tempered.compositeBlock` proves
`Langlands.Endoscopy.Tempered.CompositeBlockStatement`.

Fix a composite chart `Q` whose prescribed extension satisfies `Q.Identity`, a
Haar- and twist-compatible isomorphism `α : GL(n,E) ≃ₜ* Q.glGroup.X`, an admissible
representation `π` of `GL(n,E)` with an equivalence
`eπ : π ≃ (model of Q.rep) ∘ α`, a surjective intertwining map `q : I → π`, a
Whittaker functional `Ω` on `I` spanning its Whittaker functionals, a normalized
operator `T` for `Ω`, and the compatibility
`Q.extension (eπ (q y)) = eπ (q (T.op y))`.

## The operator

Put `A = eπ⁻¹ ∘ Q.extension ∘ eπ`, built with `Representation.Equiv.mk`. It is an
extension for `glTwist σ n hσ`: from `eπ (π h v) = model (α h) (eπ v)`, the
intertwining property `Q.intertwines` of the prescribed extension and
`α (glTwist h) = Q.twist (α h)`,

`A (π h v) = eπ⁻¹ (model (Q.twist (α h)) (Q.extension (eπ v))) = π (glTwist h) (A v)`.

## The three conclusions

1. **Lift.** `A (q y) = eπ⁻¹ (eπ (q (T.op y))) = q (T.op y)` by the compatibility
   hypothesis.
2. **Whittaker normalization.** For a Whittaker functional `ℓ` on `π`, the pullback
   `ℓ ∘ q` (`Whittaker.functionalsComap q ℓ`) is a Whittaker functional on `I`,
   hence `ℓ ∘ q = c • Ω`. Every vector of `π` is `q y` by surjectivity, and
   `ℓ (A (q y)) = ℓ (q (T.op y)) = c Ω (T.op y) = c Ω y = ℓ (q y)` by the
   normalization `Ω ∘ T.op = Ω` of `T`.
3. **Character identity.** Let `CompositeMatch Q α f z` be witnessed by
   `f ∘ α⁻¹ = Σ_k c_k φ_k` with `Q.Matches φ_k (hp k) (hm k)` and
   `Σ_k c_k · Q.value (hp k) (hm k) = z`. Then

   `twistedDistribution μ π A f`
   `= twistedDistribution μ (model ∘ α) (eπ A eπ⁻¹) f` (`twistedDistribution_eq_of_equivalent`, with admissibility of `model ∘ α` from `isAdmissible_of_equiv`)
   `= twistedDistribution (μ.map α) model Q.extension (f ∘ α⁻¹)` (`twistedDistribution_comp_equiv`)
   `= Q.extendedTheta (f ∘ α⁻¹)` (`μ.map α = Q.glGroup.haar`)
   `= Σ_k c_k · Q.extendedTheta φ_k = Σ_k c_k · Q.value (hp k) (hm k) = z`,

   by linearity of the distribution in the test function and `Q.Identity`.

No input beyond the hypotheses of the statement and these Library lemmas is used;
the Lean proof depends only on the standard axioms.
