# Reduction of normalized constant-term holomorphy on compact-finite sections

`KPNormalizedConstantTermKFiniteReduction` is the implication from
`KPContinuedConstantTermKFiniteStatement`, `KPNormalizedIntertwiningHolomorphyKFiniteStatement`
and `KPIntertwiningDivisorPairingKFiniteStatement` to
`KPNormalizedConstantTermHolomorphyKFiniteStatement`, all at the same universe.
`kpNormalizedConstantTermHolomorphyKFiniteStatement_of_inputs` proves this implication.
It uses `heckeCompletedLFunctionPoles_proof` for the poles of completed Hecke L-functions.
The three analytic inputs about the cover remain hypotheses.

## Why the section restriction works

The argument follows the normalized Weyl sum calculation of Kazhdan and Patterson,
*Metaplectic forms*, §II.1, pp. 110–113, in the form developed in
`KPNormalizedConstantTermReduction` and `KPNormalizedConstantTermAbstract`.
Here chamber agreement and meromorphy of the given continuation are required only on the
compact-finite section domain. Applying the unrestricted implication directly would require
both hypotheses on all sections.

`kpNormalizedConstantTermHolomorphyKFiniteProperties_of_inputs` instead fixes a single
section `f` whose right translates under the preimage of the standard archimedean compact
subgroup span a finite-dimensional space. It applies the continued expansion with the
restricted hypotheses, obtaining `μ`, coefficients `M w` on a common holomorphy domain
`DM`, and meromorphy of the Borel average with domain `U`. It uses the same membership
proof for `f` in normalization and pairing. The coefficients enter only as functions.
The argument never needs to treat an operator output as another compact-finite section.

## Local cancellation

Write `zᵢⱼ(ν) = n(νᵢ − νⱼ)`. Mark the positive roots for which the character
`χᵢⱼ ‖·‖^{zᵢⱼ(ν₀)}` is trivial. At `1 + zᵢⱼ(ν₀)` the root norm and the closed chamber
exclude a trivial twist, and the norm twist occurs exactly for the marked roots. At
`zᵢⱼ(ν₀)` the excluded hyperplanes rule out a norm twist. Thus `exists_completedLFunction_local`
gives analytic representatives of both factors after multiplying at the marked roots by
`zᵢⱼ(ν) − zᵢⱼ(ν₀)`. The cleared shifted factor is nonzero at the center for those roots.

Intersect the finitely many neighbourhoods of the scalar identities and the normalized
coefficients with the open strip required by the pairing. The closed chamber inequalities
put the center in that strip. Choose a ball in the intersection before fixing `g`. For the
chosen `g`, Iwasawa heights are entire in the permuted parameters. The continued coefficients
are continuous on `DM`, and the Borel average is continuous on `U`.

Apply `NormalizedConstantTerm.exists_differentiableOn_normalizedWeylSum` with inversion
sets, these heights and the local representatives. On each marked hyperplane the character
is still trivial, so the pairing input gives the required cancellation for the germs of
`w` and `w sᵢⱼ`. The abstract theorem divides out the hyperplane factors and uses the
continued expansion on `U ∩ DM` to obtain agreement throughout the ball intersected with
`U` wherever the shifted L-factors are analytic. Finally specialize the general property
to the Hilbert-symbol cover and its rational splitting.
