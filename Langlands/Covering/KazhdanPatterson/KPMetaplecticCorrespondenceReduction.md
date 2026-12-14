# Reduction of the metaplectic correspondence to unitary central characters

In `Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceReduction` the theorem
`kpMetaplecticCorrespondence_of_existence` proves the following reduction.

```lean
def KPMetaplecticCorrespondenceReductionStatement : Prop :=
  KPSquareIntegrableLiftExistenceStatement → KPSquareIntegrableDescentExistenceStatement →
    KPMetaplecticCorrespondenceStatement
```

The metaplectic correspondence of Flicker and Kazhdan (*Metaplectic correspondence*,
§26, Theorem) in the form of Zou's Proposition 3.6, for essentially square-integrable
representations with an arbitrary central character `ω`, follows from existence of the lift
and descent when `ω` is unitary. For uniqueness on the cover, `kpStarCharacterDetermination`
determines a genuine irreducible admissible representation with given central character by its
character values at the elements `x*`. On the linear side `kpCharacterLiftLinearUniqueness`
gives uniqueness when `ω` is unitary.

## Twisting by real powers

For real `t`, the cover carries the positive character `ν^t = |det ∘ p|^t`
(`kpRealPowerCharacter (projection G) t`), and `GL_r(F)` the character `|det|^{nt}`
(`realPowerCharacter (determinantNorm F r) (n * t)`). The twist of a genuine smooth
representation by `ν^t` is again genuine, since `ν^t` is trivial on `μ_n(F)`. On the category
`KPGenuineSmoothRep` this is the functor `kpRealPowerTwist`, and on `GL_r(F)` the twist is
`realPowerTwist`. We use `IsKPCharacterLift.realPowerTwist` and
`realPowerCharacter_natCast_mul_apply` from `KPCharacterLiftTwist`. The first says that
if `π̃` lifts to `π`, then `π̃ ν^t` lifts to `π |det|^{nt}`.

- `kpRealPowerCharacter_scalarPowerLift` gives `ν^t(s(zⁿ)) = |det(z · 1_r)|^{nt}` from
  `projection_scalarPowerLift` and `ν^{nt}(g) = ν^t(gⁿ)`.
- `kpTwistedCentralCharacters_compat` shows that if `(ω, ω̃)` is genuine and satisfies Zou's (3.1), then so
  does `(ω · |det|^{nt} ∘ scalar, ω̃ · ν^t)`.
- The other helpers are `kpRealPowerCharacter_neg` (`ν^{-t} = (ν^t)⁻¹`), `hasScalarCharacter_twist` and
  `hasScalarCharacter_twist_inv` (the central character of a twist),
  `isEssentiallySquareIntegrableModuloCenter_twist` (essential square-integrability modulo the
  centre is preserved by twisting with a smooth character), and `eq_of_forall_smul_eq`.

## The proof of `kpMetaplecticCorrespondence_of_existence`

From `GL_r(F)` to the cover. Let `π` be irreducible, essentially square-integrable, with central
character `ω`. Essential square-integrability gives a real `s₀` with `π |det|^{-s₀}`
square-integrable, in particular with a unitary central character. Write `-s₀ = n t`. Then
`π |det|^{nt}` has the unitary central character `ω · |det|^{nt} ∘ scalar`, and the existence
statement gives a genuine `L₁` with central character `ω̃ ν^t` lifting to it. The twist
`L = L₁ ν^{-t}` has central character `ω̃`, is essentially square-integrable modulo the centre,
and lifts to `(π |det|^{nt}) |det|^{-nt} = π`. If `L'` is another such representation lifting
to `π`, `kpCoverLiftUniqueness_of_starCharacterDetermination` applied to
`kpStarCharacterDetermination` gives `L ≅ L'`. This uses equality of the two characters
at every `x*` with regular semisimple `xⁿ`, since the right-hand sides of the two character
relations coincide and `Δ(xⁿ) ≠ 0`.

From the cover to `GL_r(F)`. Let `L` be genuine, irreducible, essentially square-integrable
modulo the centre, with central character `ω̃`. The kernel of `ω̃` is open
(`isOpen_ker_of_scalar_action`), and `exists_kpRealPowerCharacter_unitaryCentralCharacter` gives
a real `t` such that `L ν^t` has a unitary central character `ω̃ ν^t`. The matching character
`ω · |det|^{nt} ∘ scalar` of `Fˣ` is then unitary by (3.1). The descent statement gives `π₁`
lifting from `L ν^t`, and `π = π₁ |det|^{-nt}` lifts from `L` with central character `ω`. If
`π'` is another such representation, `π' |det|^{nt}` lifts from `L ν^t`. The uniqueness
statement makes it equivalent to `π₁`, and twisting back by `|det|^{-nt}`
(`realPowerTwistEquiv`, `realPowerTwist_neg_cancel`) gives `π ≃ π'`.

Zou's proof of Proposition 3.6 takes the case of one block (`k = 1`, the full group `GL_r(F)`)
from Flicker and Kazhdan, who treat square-integrable representations. The twist by real powers
above is the passage from their square-integrable representations to the essentially
square-integrable ones of Zou's statement.

## Sources and provenance

- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. §26, printed pp. 95–96: the
  character relation (26.1), the Theorem, and uniqueness by linear independence of characters.
- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`.
  "Page 11 of 33": Proposition 3.6 and the start of its proof, which takes the case `k = 1`
  from Flicker and Kazhdan.
