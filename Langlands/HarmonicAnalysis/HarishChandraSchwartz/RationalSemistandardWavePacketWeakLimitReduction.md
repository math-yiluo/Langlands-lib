# The limit of the regularized inner integrals from their local factorization

The module `RationalSemistandardWavePacketWeakLimitReduction` states
`CommonLeviRegularizedWeakLimitReductionStatement`, the implication

`CommonLeviRegularizedWeakLocalFactorizationStatement → CommonLeviRegularizedWeakLimitStatement`,

and proves it as `commonLeviRegularizedWeakLimitReduction`. The premise, stated in
`RationalSemistandardWavePacketWeakLocalFactorization`, is the factorization
`Y = Σ_k ζ_k y_k` of the inner integrals `Y(ω, ε)` near each point `(ω₀, 0)` of
`O × [0, ∞[`, with `y_k` continuous up to `ε = 0` and `ζ_k` bounded and tending to `1`
almost everywhere. The conclusion, stated in `RationalSemistandardWavePacketWeakRegularization`,
is Waldspurger's assertion (8) in the proof of Proposition VI.4.1(ii) summed over `W(G|M)`:
there are `ε₀ > 0` and `B` with `‖Y(ω, ε)‖ ≤ B` at almost every `ω` for every `ε ∈ ]0, ε₀[`,
and `Y(ω, ε) → L(ω)` as `ε → 0⁺` at almost every `ω`, where
`L(ω) = γ(G|M) c(G|M)² Σ_{s ∈ W(G|M)} E^M_M[(°c_{P'|P}(s, ω)ψ_ω)(1, 1)](m)` is
`sourceWeylScale hG C.presentation hK t.1` times the Weyl conjugacy sum of
`constantTermWeylOrbit C (lift w) v ω 1 m`.

Waldspurger reduces (8) to the behaviour of the inner integrals near each point `(χ, 0)`
(p. 312: "il suffit de fixer `χ ∈ Im X(M)` et d'étudier le comportement de `Y` au voisinage
du point `(χ, 0)`"), and concludes from the local factorization that `Y` is bounded on
`{χ_λ ; λ ∈ U} × ]0, ε₀[` for a neighbourhood `U` of `0` (p. 313). The passage from these
local bounds to a bound on `O × ]0, ε₀[` uses the compactness of the orbit `O`. This module
carries out that passage, and the corresponding one for the limit, in the form the Lean
statements take.

## The general lemmas

The module proves two facts about a topological space `X` with a measure `vol`, a function
`Y : X → ℝ → ℂ` and a function `L : X → ℂ`.

- `exists_local_bound_tendsto`: let `X` be locally compact. Suppose `N₀` is a neighbourhood
  of `x₀`, `ε₀ > 0`, the functions `y_k` (`k < n`) are continuous on `N₀ × [0, ε₀[`,
  `‖ζ_k(x, ε)‖ ≤ c` on `N₀ × ]0, ε₀[`, and at almost every `x ∈ N₀` we have
  `ζ_k(x, ε) → 1` as `ε → 0⁺`, `Y(x, ε) = Σ_k ζ_k(x, ε) y_k(x, ε)` for `ε ∈ ]0, ε₀[`, and
  `Σ_k y_k(x, 0) = L(x)`. Then there are a neighbourhood `U` of `x₀`, an `ε₁ > 0` and a real
  `B` such that, for every `ε ∈ ]0, ε₁[`, `‖Y(x, ε)‖ ≤ B` at almost every `x ∈ U`, and
  `Y(x, ε) → L(x)` as `ε → 0⁺` at almost every `x ∈ U`.

  Proof: choose a compact neighbourhood `U ⊆ N₀` of `x₀` (`local_compact_nhds`) and put
  `ε₁ = ε₀ / 2`. The set `U × [0, ε₀/2]` is compact and contained in `N₀ × [0, ε₀[`, so each
  `y_k` is bounded there by some `D_k` (`IsCompact.exists_bound_of_continuousOn`), and
  `‖Y‖ ≤ Σ_k c D_k` wherever the factorization holds. For the limit, at a point `x ∈ U`
  where the almost-everywhere clauses hold, the path `ε ↦ (x, ε)` tends to `(x, 0)` within
  `N₀ × [0, ε₀[` as `ε → 0⁺`, so `y_k(x, ε) → y_k(x, 0)` by continuity within that set;
  hence `Σ_k ζ_k(x, ε) y_k(x, ε) → Σ_k y_k(x, 0) = L(x)`, and `Y(x, ·)` agrees with this sum
  on `]0, ε₀[`, a neighbourhood of `0` within `]0, ∞[`.
- `exists_bound_tendsto_of_localFactorization`: let `X` be compact and locally compact, and
  suppose every point `x₀` has a local factorization as above (with its own `N₀`, `ε₀`, `n`,
  `ζ`, `y` and `c`). Then there are `ε₀ > 0` and `B` such that, for every `ε ∈ ]0, ε₀[`,
  `‖Y(x, ε)‖ ≤ B` at almost every `x`, and `Y(x, ε) → L(x)` as `ε → 0⁺` at almost every `x`.

  Proof: the previous lemma gives, for every `x₀`, a neighbourhood `U(x₀)` with a bound
  `B(x₀)` for `ε < ε₁(x₀)` and the limit almost everywhere on `U(x₀)`. Compactness gives a
  finite set `s` of points whose neighbourhoods cover `X` (`CompactSpace.elim_nhds_subcover`).
  Take `ε₀` the least element of `{1} ∪ {ε₁(z) ; z ∈ s}` (the `1` makes the set nonempty
  when `s` is empty) and `B = Σ_{z ∈ s} |B(z)|`. For a fixed `ε ∈ ]0, ε₀[` the finitely many
  almost-everywhere bounds hold simultaneously at almost every `x` (`eventually_all_finset`),
  and each `x` lies in some `U(z)`, so `‖Y(x, ε)‖ ≤ B(z) ≤ B`. The limit is obtained in the
  same way.

## The orbit

Two facts about the orbit `O = GlobalForm.OrbitPoint a ha mu t` are proved.

- `orbitPoint_compactSpace`: `O` is compact. The unitary unramified characters of the Levi
  model `chosenLeviModel t.1` are homeomorphic, as a topological group, to a finite product
  of circles by `LeviModel.unitaryCoordinates`, hence compact, and
  `compactSpace_discreteSeriesOrbit` transfers compactness to the orbit.
- `orbitPoint_locallyCompactSpace`: `O` is locally compact. The same coordinates make the
  unitary unramified characters locally compact, and `O` is their image under the open
  quotient map `discreteSeriesOrbitMap` (`isOpenQuotientMap_discreteSeriesOrbitMap`);
  `IsOpenQuotientMap.locallyCompactSpace` transfers local compactness.

## The proof of the reduction

`commonLeviRegularizedWeakLimitReduction` introduces the hypotheses of
`CommonLeviRegularizedWeakLimitStatement`, installs the finiteness of the relative Weyl group
(`hG.finite_relativeWeylGroup i hi`) and the two orbit instances above, and applies
`exists_bound_tendsto_of_localFactorization` to the orbit measure
`GlobalSynthesis.componentOrbitMeasure a ha mu hindex t`, the function
`Y(ω, ε) = commonLeviRegularizedWeakInner C Q hK τ t q hFactor ε v m ω` and the limit
function `L` above. Its hypothesis at each point `ω₀` is
`CommonLeviRegularizedWeakLocalFactorizationStatement` applied to the same hypotheses and
`ω₀`.

## Source

[J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333](https://doi.org/10.1017/S1474748003000082),
source ID `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`; PDF page =
printed page − 234. The proof of Proposition VI.4.1(ii), printed pp. 310–313 (PDF
pp. 76–79): assertion (8) on p. 311, the reduction to the neighbourhood of a point `(χ, 0)`
on p. 312 and the passage from the local bound to the bound of (8) on p. 313.
