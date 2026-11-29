# The arithmetic Galois action at the lift of a rational point

`Langlands.Henniart.Laumon.rationalNearbyStalkGalois` proves
`RationalNearbyStalkGaloisStatement` ([statement](NearbyCycles.md)). For a rational point
`x₀` of the special fibre of `f : X ⟶ Spec (endRing k)`, the maps
`rationalNearbyStalkAction Λ B x₀ hx₀ σ` on the coefficient complex of the nearby stalk at
the lift `rationalStrictChartPoint x₀ hx₀` satisfy

- `act 1 = 𝟙 _`, and
- `act (σ * τ) = act τ ≫ act σ` for all `σ, τ ∈ Gal(endGenericClosure k/endField k)`.

By definition, `rationalNearbyStalkAction Λ B x₀ hx₀ σ` is `arithmeticNearbyStalkAction` with:

- the map `ι = endStrictRingHom k`;
- the point `rationalStrictChartPoint x₀ hx₀`;
- the ring map `strictResidueGalois σ` of the residue ring `strictResidueRing k`;
- the proofs `strictRingGalois_comp_endStrictRingHom σ` and
  `rationalStrictChartPoint_galois x₀ hx₀ σ`.

The proof unfolds this definition and applies two stalk laws of `NearbyCyclesGaloisStalk`.

- The unit law follows from `arithmeticNearbyStalkAction_eq_id_of_eq`, whose remaining
  hypothesis is `strictResidueGalois 1 = RingHom.id _`.
- The composition law follows from `arithmeticNearbyStalkAction_mul_of_eq`, whose remaining
  hypothesis is `strictResidueGalois (σ * τ) = (strictResidueGalois σ).comp (strictResidueGalois τ)`.

Both remaining hypotheses are proved by `Ideal.Quotient.ringHom_ext`: after composition with
the quotient map from the strict ring, the two sides agree elementwise by definition.

The implicit and instance arguments of the two lemmas are written `(_)`. They are filled by
unification with the unfolded definition, not by instance search, so that the instances agree
syntactically with those of `rationalNearbyStalkAction`.
