# Proof of the natural stalk form of Laumon's Lemme (2.4.2.1) (ii)

Module `Langlands.Correspondence.Laumon.LocalFourierInfinityZeroNaturalStalkProof`. It imports
`LocalFourierInfinityZeroStalkNaturality`, `LocalFourierChartFunctorialComparisonProof` and
`LocalFourierChartComparisonNaturality`.

## Result

`localFourierInfinityZeroNaturalStalk : LocalFourierInfinityZeroNaturalStalkStatement.{u}`.
The statement is in the module `LocalFourierFiniteTargetPhaseInputs`. For every finite field `k`,
prime `ℓ ≠ char k`, character `ψ`, system `S` of vanishing-cycles maps on the strict finite chart
at the origin with `S.IsSystem` and local system `T`, it asks for isomorphisms

`H⁻¹(stalk at (∞, s̄) of finiteFourierChartVanishingCycles ℓ ψ 0 K) ≅ localFourierInfinityZero ℓ ψ V`,

one for each representative `e : L(q)^* K ≅ V[1]` at the phase `(∞,0')`. These isomorphisms must
intertwine the action of `S` with `localFourierInfinityZeroAction ℓ ψ T V` and be natural in
`(K, V, e)`. This is Laumon 1987, Lemme (2.4.2.1) (ii), printed p. 162, read on stalks, with the
functoriality of vanishing cycles and of their Galois actions of SGA 7 XIII (2.1.1)–(2.1.2).

## Proof

- `localFourierInfinityZeroNaturalStalk_of_choice`: fix a system `S₀` on the global chart of
  `(∞,0')` with `S₀.IsSystem`, a local system `T₀` and a kernel identification `bc`. Choose for
  every `K` a weakly étale exchange `t K` (`IsLocalFourierChartExchange`). Choose for every `K`
  and `V` an invertible shift comparison `θ K V` on the local kernel of `V`. Assume that for every
  representative `e` the chart comparison of `(K, e)` is equivariant for `S₀` and `T₀`
  (`IsLocalFourierChartEquivariant`).
  Assume the naturality square of the chart comparisons at the closed pair. Then the family
  `localFourierInfinityZeroStalkIso ℓ ψ T₀ bc K V e (t K) _ (θ K V) _` satisfies the statement
  for `S` and `T`. The equivariance clause is `localFourierInfinityZeroStalkIso_comm`. The
  naturality clause is `localFourierInfinityZeroStalkIso_naturality`, applied to the chart
  square for the maps `d = (e.shiftedSourceIso ℓ).hom` and `d' = (e'.shiftedSourceIso ℓ).hom`.
  These maps are compatible with `g` and the extension by zero of `h` by
  `shiftedSourceIso_naturality_infinityZero`.
- `localFourierInfinityZeroNaturalStalk_of_chartNaturality`: the statement follows from the chart
  naturality square at `(∞,0')`, taken as a hypothesis `hb` quantified over all inputs. The data
  `S₀`, `T₀`, `bc`, `t` and `θ` come from `localFourierChartFunctorialComparison` at
  `.infinityZero` (module `LocalFourierChartFunctorialComparisonProof`). That theorem gives
  `S₀.IsSystem` and, for every `K` and every complex `Y`, an exchange and an invertible shift
  comparison with equivariant chart comparison. They are extracted with `choose`.
- `localFourierInfinityZeroNaturalStalk` discharges `hb` with
  `localFourierChartComparison_naturality ℓ ψ .infinityZero`.

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.4.2) and Lemme (2.4.2.1), printed p. 162.
- P. Deligne, *Le formalisme des cycles évanescents*, in *Groupes de monodromie en géométrie
  algébrique (SGA 7 II)*, LNM 340 (1973), Exposé XIII, (2.1.1)–(2.1.2), printed pp. 98–100.
