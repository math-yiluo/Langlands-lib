# A strictly henselian ring fixed by the local inertia group

The module `Langlands.Cohomology.EtaleSmoothProperInertia.InertiaFixedRing`
constructs, for a number field `F` and a finite place `v`, a strictly henselian
local ring `A` between `O_(v) = v.valuationSubringAtPrime F` and
`F̄ = AlgebraicClosure F` on which the local inertia group at `v` acts trivially.
Here the local inertia group is the Library's `localInertia v`, acting on `F̄`
through `localRestriction v` along Mathlib's chosen closure embedding.
Mathematically `A` is the strict henselization of `O_(v)` inside `F̄`. It is the
ring of invariants `(B_Q)^{I_Q}` of the inertia group of a prime `Q` above `v`,
acting on the localization of the integral closure `B` of `O_(v)` in `F̄`. This
ring and its strict henselianity are taken from the weil-conjectures package
(`Ideal.inertiaInvariants`, `Ideal.isStrictlyHenselianLocalRing_inertiaInvariants`
in `WeilConjectures.RingTheory.InertiaIndEtale`).

## Notation

`F_v = Global.FiniteCompletion F v` is the completion. It is a nontrivially
normed field through the scoped instance `Valued.toNontriviallyNormedField`.
`localClosureIntegers v` is the valuation ring of the spectral valuation on an
algebraic closure `F̄_v` of `F_v` (`Langlands.LocalGalois.extensionIntegers`).
Its residue field is the one on which the Library's `localResidueAction v` acts.
`localInertia v` is the kernel of that action.

## Declarations

- `norm_embedding_le_one_of_mem_valuationSubringAtPrime`: elements of `O_(v)`
  have norm at most `1` in `F_v`. This uses `‖x‖ = adicAbv F v x`
  (`FinitePlace.norm_embedding`) and `v.valuation F x ≤ 1` on `O_(v)`
  (`valuationSubringAtPrime_le_valuation`).
- `closureRingHom v : F̄ →+* F̄_v`: Mathlib's chosen closure embedding
  `chosenClosureEmbedding (FinitePlace.embedding v)`, as a ring map. Its two
  properties are `closureRingHom_algebraMap` (it extends `F → F_v`) and
  `closureRingHom_localRestriction` (`closureRingHom (σ_i x) = i (closureRingHom x)`
  for `σ_i = localRestriction v _ i`; this is the Library's
  `localRestriction_commutes`).
- `valuationSubringToLocalClosureIntegers`: `O_(v)` maps into
  `localClosureIntegers v`, since the spectral norm extends the norm of `F_v`
  (`spectralNorm_extends`).
- `closureEmbedding_mem_of_isIntegral`: an element of `F̄` integral over `O_(v)`
  is sent into `localClosureIntegers v`. Its image is integral over the valuation
  ring (`IsIntegral.map_of_comp_eq`), and a valuation ring contains every
  element integral over it (`Valuation.Integers.mem_of_integral`).
- `integralClosureToLocal`: the resulting ring map
  `B = integralClosure O_(v) F̄ ⟶ localClosureIntegers v`.
- `localPrime v`: the prime `Q` of `B`, the preimage of the maximal ideal of
  `localClosureIntegers v`.
- `localRestriction_mem_inertia`: for `i ∈ localInertia v`, the element
  `σ_i ∈ Gal(F̄/F)` lies in the inertia group `Q.inertia` (Mathlib's
  `Ideal.inertia`, the elements with `σ b - b ∈ Q` for all `b`). Indeed `i` acts
  trivially on the residue field of `localClosureIntegers v`. So
  `i(y) - y` lies in its maximal ideal for `y = closureRingHom b`, and
  `closureRingHom (σ_i b) = i (closureRingHom b)`.
- `inertiaFixedRing F v := Ideal.inertiaInvariants F (localPrime v)`, the ring
  `(B_Q)^{I_Q}`.
- An instance: `F̄` is algebraic over `O_(v)` (`Algebra.IsAlgebraic.trans`
  through `F`, the fraction field of `O_(v)`).
- `isStrictlyHenselianLocalRing_inertiaFixedRing`: `inertiaFixedRing F v` is a
  strictly henselian local ring, by weil-conjectures'
  `Ideal.isStrictlyHenselianLocalRing_inertiaInvariants`.
- `exists_strictlyHenselian_inertiaFixed`: there are a strictly henselian local
  ring `A`, a ring map `φ : O_(v) ⟶ A` and a ring map `ι : A ⟶ F̄` such that

  - `ι ∘ φ` is the inclusion `O_(v) ⟶ F ⟶ F̄`, and
  - for every `i ∈ localInertia v`, `σ_i ∘ ι = ι` with
    `σ_i = localRestriction v (chosenClosureEmbedding (FinitePlace.embedding v)) i`.

  Take `A = inertiaFixedRing F v`, `φ` its algebra map and
  `ι = Ideal.inertiaInvariantsToField`. The first property holds because `ι` is
  an `O_(v)`-algebra map. The second is weil-conjectures'
  `Ideal.inertiaInvariantsToField_fixed` together with
  `localRestriction_mem_inertia`.
