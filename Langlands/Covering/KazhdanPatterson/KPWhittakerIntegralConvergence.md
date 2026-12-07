# Convergence, Whittaker property and translation rule of the Jacquet integrals

This module proves the first three facts about the Jacquet integrals of Kazhdan and Patterson
(*Metaplectic forms*, §I.3, printed p. 74, PDF p. 41) that `KPWhittakerIntegralStatement` asserts.
They concern the integrand `kpWhittakerIntegrand hn P ψ η g f`, that is
`u ↦ conj(θ(u)) · P.scalarValue hn f (η g⁻¹ u)` on the lifted upper unipotent group
`U = kpWhittakerSubgroup σ D hn`. Here `σ` is any central two-cocycle on `GL_{m+1}(F)` with values in
`μ_n(F)`, with a local splitting `D`. The proofs use no torus formula for `σ`; the convergence
chamber enters only through the hypothesis `hconv` of the first theorem below. The module
`Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralProof` assembles the results.

## Generic measure theory

- `integrable_comp_continuousMulEquiv`: on a second countable, locally compact group with a Haar
  measure `μ`, composing an integrable function with a continuous automorphism `c` keeps it
  integrable. The image measure `μ.map c` is a left Haar measure, hence a constant multiple of `μ`
  (`Measure.isMulLeftInvariant_eq_smul`).
- `regular_of_isHaarMeasure`: such a Haar measure is regular, because it is a multiple of
  `Measure.haarMeasure K` for a positive compact `K`. The same fact is
  `Langlands.TraceFormula.regular_of_isHaarMeasure`. That module lies outside the covering-group
  modules, so the lemma is proved again here.

## The lifted upper unipotent group

Let `g` be a lift of the permutation matrix of the longest element `Fin.revPerm`
(`projection σ g = permutation (m + 1) F Fin.revPerm`).

- `kpIntertwiningSubgroup_eq_kpWhittakerSubgroup`: the lifted intertwining subgroup
  `kpIntertwiningSubgroup σ D hn g` is all of `U`. By `mem_kpIntertwiningSubgroup_iff`, its
  elements are the lifts of upper unipotent matrices `u` for which `w₀⁻¹ u w₀` is lower unipotent,
  where `w₀` is the projection of `g`. For the longest permutation matrix this holds for every upper
  unipotent `u`. The lower unipotent group is the conjugate of the upper one by the long Weyl
  element.
- `kpWhittakerSubgroup_secondCountableTopology`: `U` is second countable. The coordinates
  `kpInversionCoordinates` for such a `g` identify the intertwining subgroup, which is `U`, with a
  finite power of `F`.
- `kpWhittaker_isMulRightInvariant`: every Haar measure on `U` is right invariant. Each element of
  `U` lies in a compact open subgroup (`kpWhittakerSubgroup_compactOpenCover`), and the measure is
  regular, so
  `Aubert.General.IntegralIdentification.isMulRightInvariant_of_forall_mem_compactOpen` applies.

## Absolute convergence (item 1)

`integrable_kpWhittakerIntegrand` assumes `hconv`: for every Haar measure `μ'` on the lifted
intertwining subgroup of `g`, every `f` and every `x`, the function
`a ↦ P.scalarValue hn f (g⁻¹ a x)` is integrable. These are the integrands of the long intertwining
integral, whose convergence `kpIntertwiningConvergenceAtCover` gives in the convergence chamber.
The theorem concludes that the Jacquet integrand at every `η` of the covered torus is integrable
for every Haar measure `μ` on `U`.

The proof goes as follows. Put `x = g η g⁻¹`, the torus element `(torusPermutationConj σ hg).symm η`.
Then `η g⁻¹ u = g⁻¹ (x u x⁻¹) x`.

1. Transport `μ` to the intertwining subgroup along the identification with `U`; the image is a Haar
   measure. Then `hconv` makes `u ↦ P.scalarValue hn f (g⁻¹ u x)` integrable on `U`.
2. Conjugation by `x` normalizes `U` (`HaarModulus.normalizerConj`). By
   `integrable_comp_continuousMulEquiv`, `u ↦ P.scalarValue hn f (g⁻¹ (x u x⁻¹) x)` is integrable.
3. Multiply by the continuous function `conj(θ(u))`, which has absolute value one
   (`Integrable.bdd_mul`).

## Whittaker property (item 2)

- `kpWhittakerCharacter_mul_conj`: `θ(y) · conj(θ(y)) = 1`.
- `integral_kpWhittakerIntegrand_action`: for `y ∈ U`, the integral of the integrand of `ρ(y) f`
  equals `θ(y)` times the integral of the integrand of `f`. Pointwise, the integrand of `ρ(y) f` at
  `u` is `θ(y)` times the integrand of `f` at `u y`, since `θ(u y) = θ(u) θ(y)` and
  `θ(y) conj(θ(y)) = 1`. The substitution `u ↦ u y` is
  `integral_mul_right_eq_self`, valid for the right invariant measure.

## Translation rule (item 3)

- `kpWhittakerShiftFactor_eq` writes `kpWhittakerShiftFactor hn P h` as the half modulus times the
  inducing character.
- `kpWhittakerIntegrand_shift`: for `h` in the maximal commutative subgroup `P.subgroup`, the
  integrand at `h η` is `kpWhittakerShiftFactor hn P h` times the integrand at `η`. This is the
  covariance `P.scalarValue_mul` of scalar values, `S_f(h y) = δ^{1/2}(h) ω(h) S_f(y)`, at
  `y = η g⁻¹ u`, with `kpTorusHalfModulus_val` identifying the half moduli.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
§I.3, printed p. 74 (PDF p. 41). The source says that the integral converges absolutely for
dominant `ω` as in Lemma I.2.3 b), that `λ_η` is clearly a Whittaker functional, and that
`λ_{hη} = (ω'μ)(h) λ_η` for `h ∈ H̃_*`. The proofs above supply the details: the reduction of
convergence to the long intertwining integral by conjugation, and the substitution in the integral.
