# Galois equivariance of the finite Fourier stalk restriction

Module `Langlands.Correspondence.Laumon.FourierFiniteCyclesEquivariance`, namespace
`Langlands.Henniart.Laumon`. It imports `FourierFiniteCyclesFactorization` and
`FourierFiniteCyclesStalkEquivariance` (both in `Langlands.Correspondence.Laumon`) and the tactic
module `Langlands.Tactic.KernelApplication`.

## Notation

`k` is a finite field, `ℓ` a prime different from its characteristic, `Λ` the condensed ring
`Profinite.padicAlgClRingObj ℓ`, `κ` a field over `k`, `a : κ` and `ι = endStrictRingHom κ`. `π`
is the arithmetic finite chart `fourierTraitProjection p b` over the trait `S_a`, and `f₀` the
identity chart of `S_a`. `S` and `T` are vanishing-cycles maps (`VanishingCyclesMaps`) on `π` and
on `f₀`. `t` is a family of third components along the strict chart map of `π ⟶ f₀`, and `ht`
says that `t` is a natural proper exchange (`IsNaturalVanishingCyclesProperExchange`) for `S`,
`T`. `K` is a bounded constructible complex on the source line, `B` its chart kernel
`finiteFourierChartKernel ℓ ψ a K`, and `σ` an element of the arithmetic Galois group
`Gal(endGenericClosure κ / endField κ)`.

## Statements

- `comp_intertwines_of_heq`. A formal identity in categories `C₀`, `C₁` with endofunctors `Lg`,
  `Lg'`, a functor `Rc : C₁ ⥤ C₀` and `β : Rc ⋙ Lg ⟶ Lg' ⋙ Rc`. Let `M = P ≫ Q`. If
  `V = Q ≫ t` intertwines an action `act₁` with an action `a` through `β`, and `P` intertwines
  `act₀` with `act₁`, then `M ≫ t` intertwines `act₀` with `a` through `β`. The conclusion is
  stated at objects, a functor, a transformation, an action and maps that are equal, or
  heterogeneously equal, to those of the hypotheses; this lets the statement be applied with
  the objects written as in the goal.
- `vanishingCyclesArithmeticExchange_eq_comp`. For a vanishing-cycles map `S₂` on the target
  chart and a family `t` of third components, `vanishingCyclesArithmeticExchange … S₂ t B` is
  `S₂.map` of the base change map of `strictChartProjectionSquare` at `B`, followed by `t` at the
  strict chart pullback of `B`. This holds by definition.
- `finiteFourierExchange_intertwines_of_eq`. Let `T` be a system (`T.IsSystem`) and `t` a natural
  proper exchange for `S`, `T`. Let `fAC` be a map from the complex
  `finiteFourierTargetComplex ℓ ψ a K` on `S_a` to `Rπ_* B` such that
  `finiteFourierTargetComparison ℓ ψ a K` is `Ld^* fAC` followed by the base change map of the
  strict chart projection square at `B`. Let `m` be
  `T.map (finiteFourierTargetComparison ℓ ψ a K) ≫ t (B^nr)`, a map from the vanishing cycles of
  the transform on the identity chart to the special-fibre direct image of the vanishing cycles
  of `B`. Then `L(s_σ)^* m`, followed by the base change map of the Galois square of the special
  fibres (`finiteFourierChartSpecial_galoisSquare`) and the direct image of the action `S.act` of
  `σ` on `RΦ(B)`, equals the action `T.act` of `σ` on the vanishing cycles of `K'|_{S_a}`
  followed by `m`.
- `finiteFourierExchange_intertwines`. The same conclusion without the map `fAC`: it is
  `finiteFourierExchange_intertwines_of_eq` with `fAC = finiteFourierArithmeticComparison ℓ ψ a K`
  and the equation `finiteFourierTargetComparison_eq_chartKernel` (module
  `FourierFiniteCyclesFactorization`). The statement has the form of the hypothesis of
  `finiteFourierStalkRestriction_intertwines`.
- `finiteFourierStalkRestriction_equivariant`. With the same hypotheses, the map induced on
  stalk complexes by `finiteFourierStalkRestriction` intertwines the actions of `σ`. These are
  `rationalPointStalkAction` on the stalk of `RΦ(B)` at `(∞, s̄)` and on the stalk of
  `RΦ_{η̄}(K')` at `s̄`. This is clause 4 of `IsFiniteFourierStalkComparison`, the Galois
  compatibility of the isomorphism in Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil* (Publ. Math. IHÉS 65, 1987), (2.3.2).

## Proofs

`comp_intertwines_of_heq`. Substitute the equalities, then `Functor.map_comp`, the hypothesis
for `V` and the hypothesis for `P`.

`vanishingCyclesArithmeticExchange_eq_comp`. By `rfl`.

`finiteFourierExchange_intertwines_of_eq`. By the hypothesis on `fAC` and functoriality of `T`
(composition law of `T.IsFunctorial`), `m` is `T.map (Ld^* fAC)` followed by the arithmetic
exchange `vanishingCyclesArithmeticExchange … T t B`
(`vanishingCyclesArithmeticExchange_eq_comp`). The third law of
`IsNaturalVanishingCyclesProperExchange` is the required intertwining for the arithmetic
exchange at `B`, and the naturality of the action of `T` (second part of `T.IsEquivariant`) at
`fAC` moves `T.map (Ld^* fAC)` across the actions. `comp_intertwines_of_heq` combines these
facts, with the objects of the conclusion given explicitly in the form of the goal. The
hypotheses contain proofs of equal propositions that are not syntactically equal; the tactic
`canon_all` (module `Langlands.Tactic.KernelApplication`) replaces them by common
representatives, and `exact_mod_proofs_defeq` closes the goal, which differs from the type of
the combined term only in proofs.

`finiteFourierExchange_intertwines`. The application described above.

`finiteFourierStalkRestriction_equivariant`. `finiteFourierStalkRestriction_intertwines` (module
`FourierFiniteCyclesStalkEquivariance`) applied to `finiteFourierExchange_intertwines`.
