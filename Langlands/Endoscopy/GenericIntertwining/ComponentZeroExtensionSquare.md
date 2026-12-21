# The extended self-maps on an open subgroup and extension by zero

Module: `Langlands.Endoscopy.GenericIntertwining.ComponentZeroExtensionSquare`.

## Setting

`G` is a locally compact nonarchimedean group, `H ≤ G` an open subgroup that is itself
locally compact and nonarchimedean, `D : Parabolic G` a parabolic datum with
`D.P ≤ H`, and `w : Lift D D` a Weyl lift whose representative `w.rep` lies in `H`.
The typical case is `G = O(2n, F)`, `H = SO(2n, F)`, a parabolic of `O(2n)` contained
in `SO(2n)`, and a Weyl element represented in `SO(2n)`, as in AGIKMS Remark D.2.2
(tex label `appa-o1`), where the argument for `O_{2n}` is reduced to `G° = SO_{2n}`.

The module `ComponentModel` provides the restricted parabolic `Component.part hN`
(the datum `D ∩ H` of `H`), the restriction `Component.leviPart hN π` of a
representation `π` of `D.M` to the Levi `D.M ∩ H`, and the restricted lift
`Component.partLift hN hN w hw : Lift (part hN) (part hN)` with representative `w.rep`.
The module `ComponentWeyl` provides the homeomorphism
`Component.partQuotient hN hN w hw` between the Weyl quotient `w.domain` of `w` and
that of `partLift`, sending the class of `y ∈ D.N` to the class of the same element of
`D.N ∩ H`. The module `ComponentZeroExtension` provides `Component.radical_le`
(`D.P ≤ H` gives `D.N ≤ H`) and the extension by zero `Component.zeroExtension ho hP π`
from `(part _).ind (leviPart _ π)` on `H` to the restriction to `H` of `D.ind π`.

For a representation `π` of `D.M`, `w.act π` is its Weyl translate and, for an
intertwining operator `R : D.ind π → D.ind (w.act π)` and an equivalence
`A : w.act π ≃ π`, `w.selfMap π R A` is the self-map of `D.ind π` obtained by composing
`R` with the map induced by `A` (the extended intertwining operator of AGIKMS §1.8).

## Declarations

- `Component.partQuotientMeasurable hN w hw`. The inverse of `partQuotient` as a
  measurable equivalence from the Weyl quotient of `partLift` to that of `w`, for any
  Borel measurable structures on the two quotients. `partQuotientMeasurable_mk`: it
  sends the class of `y ∈ D.N ∩ H` to the class of `y` in `D.N` (by `rfl`).
- `Component.map_partQuotient_map hN w hw μ`. For a measure `μ` on `w.domain`, pushing
  `μ` forward along `partQuotient` and then along `partQuotientMeasurable` returns `μ`.
- `Component.partExtension hN w hw A`. For `A : w.act π ≃ π`, the same linear
  equivalence of the carrier, viewed as an equivalence from the Weyl translate of
  `leviPart hN π` under `partLift` to `leviPart hN π`; it intertwines because the
  action of `D.M ∩ H` on both sides is the restriction of the action of `D.M`.
  `partExtension_apply`: `partExtension hN w hw A x = A x`.
- `Component.zeroExtension_selfMap`. Let `ho : IsOpen H` and `hP : D.P ≤ H`, and write
  `hN := radical_le hP`. Let `μ` be a measure on `w.domain`, `π : ℂ → Representation ℂ D.M V`
  a family of representations, `R z : D.ind (π z) → D.ind (w.act (π z))` and
  `T z : (part hN).ind (leviPart hN (π z)) → (part hN).ind ((partLift ..).act (leviPart hN (π z)))`
  families of intertwining operators. Assume that `R` with `μ` and `T` with the
  pushforward measure `μ.map (partQuotient ..)` are Weyl lines (`Tempered.WeylLine`)
  for subgroups `K ≤ G`, `L ≤ H`, a point `s` in a preconnected set `S ∋ 0` and a scalar
  `r` that is nonzero on a punctured neighbourhood of `s`: on that neighbourhood
  `r z • R z` and `r z • T z` are given by the Weyl integrals for these measures, and
  their matrix coefficients on `K`- and `L`-flat families of sections are meromorphic
  on `S` and continuous at `0`. Assume further that `π 0` is smooth, that `D.M ∩ H` has
  arbitrarily small compact open subgroups, that `K ∩ H ≤ L`, and that every section
  of `(part hN).ind (leviPart hN (π 0))` is the value at `0` of an `L`-flat family.
  Then for every `A : w.act (π 0) ≃ π 0`,

  `w.selfMap (π 0) (R 0) A ∘ zeroExtension ho hP (π 0)
    = zeroExtension ho hP (π 0) ∘ (partLift ..).selfMap (leviPart hN (π 0)) (T 0) (partExtension hN w hw A)`.

## Mathematical content

Extension by zero identifies the induced representation of `H` from `D ∩ H` with the
sections of the induced representation of `G` from `D` supported in `H`. When `w` is
represented in `H`, the Weyl integral of a section supported in `H` only involves its
values on `H`, so the unnormalized intertwining operators of `w` and of the restricted
lift correspond under extension by zero for measures that correspond under the
identification of the two Weyl quotients. Normalizing by the same scalar `r` and
passing to the value at `0` by meromorphic continuation preserves the correspondence,
and composing with the same extension `A` on the common carrier gives the square for the
extended self-maps.

The proof applies `Tempered.zeroExtensionCompatibility` (module
`Tempered.ZeroExtensionCompatibilityProof`), the general square for an open subgroup,
to the data `Q = part hN`, `u = partLift hN hN w hw`, the identification
`subgroupOfContinuousEquiv hN : D.N ∩ H ≃ D.N`, the measures `μ.map (partQuotient ..)`
and `μ` with `partQuotientMeasurable` between them, the identity of the carrier, and
`j z = zeroExtension ho hP (π z)`. The value conditions on `j` are
`zeroExtension_eval_mem` and `zeroExtension_eval_not_mem`. The condition that smooth
functionals of `leviPart hN (π 0)` are smooth for `π 0` holds because `D.M ≤ H`, so
`leviPart hN (π 0)` is `π 0` composed with the topological isomorphism
`D.M ∩ H ≃ D.M`, and smooth duals agree under such a pullback
(`Plancherel.smoothVectors_dual_comp_continuousMulEquiv`); the smoothness of
`leviPart hN (π 0)` follows from that of `π 0` in the same way (`isSmooth_comp`).

## Provenance

Derived. The comparison of intertwining operators across induction from an open
subgroup containing the parabolic and the Weyl representative is the standard
compatibility used in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups* (arXiv 2410.13504v3), Remark D.2.2, to pass from `O_{2n}` to
`SO_{2n}`; the extended intertwining operator follows §1.8 and normalized induction
§1.7. The module only specializes `Tempered.zeroExtensionCompatibility` to the
restricted parabolic, lift and extension by zero of `ComponentModel`, `ComponentWeyl`
and `ComponentZeroExtension`.
