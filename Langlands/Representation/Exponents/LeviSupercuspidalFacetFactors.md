# A wall crossing between two parabolics with a common Levi

This module proves, under explicit premises, the representation-theoretic half of one step
of the gallery replacing Renard's factorization into elementary Weyl elements (Renard
2026, VI.5.4 Theorem, proof of (i) ⇒ (iii), printed p.175 / PDF p.181: "comme
`r_Q = r_{Q∩S} ∘ r_T` et `i_P = i_T ∘ i_{P∩S}`, on en déduit (iii) dans le cas où `w` est
élémentaire"; source `renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).

## Result

`haveSameJordanHolderFactors_of_facet hfilt hns hhom hfl hG …` assumes VI.5.3 (iii)
(`LeviJacquetInductionSupercuspidalFiltrationStatement`), VI.5.3 (ii)
(`LeviJacquetInductionNoSupercuspidalStatement`), the internal (i) ⇒ (ii) statement
(`LeviSupercuspidalAssociationHomStatement`) and the internal finite-length statement
(`LeviSupercuspidalInductionFiniteLengthStatement`, module
`LeviSupercuspidalInductionFiniteLengthReduction`), all at carrier universe `v`. The
group-theoretic data are:

- actual parabolics `P_x = M N_x`, `P_y = M N_y` of `G` and `P_μ = S U_μ`;
- actual parabolics `Q_x`, `Q_y` of `S` with rational Levi maps from `M` and the same Levi
  embedding into `S` (`my ≫ qy = mx ≫ qx`), composing to the Levi embeddings of `P_x`, `P_y`
  in `G`;
- `P_x(k), P_y(k) ⊆ P_μ(k)` and `Q_x(k) = S(k) ∩ P_x(k)`, `Q_y(k) = S(k) ∩ P_y(k)` inside
  `G(k)` (the hypotheses of the published `LeviParabolicTransitivityStatement`);
- every actual parabolic of `S` with that Levi embedding has the range of `Q_x` or `Q_y`.

For every irreducible `ρ` of `M(k)` with vanishing Jacquet modules along all proper actual
parabolics of `M`, the conclusion is
`HaveSameJordanHolderFactors (i_{P_x} ρ) (i_{P_y} ρ)`.

## Proof

1. The maximal case `leviSupercuspidalTwoParabolicFactors_of_inputs` (module
   `LeviSupercuspidalTwoParabolicFactors`), applied in the connected reductive group `S`
   (its points carry the Levi-point topology of `P_μ`, which is locally compact and
   nonarchimedean by the published `leviPoints_locallyCompactSpace` and
   `leviPoints_nonarchimedeanGroup`), gives matching factors of `i^S_{Q_x} ρ` and
   `i^S_{Q_y} ρ`.
2. The published `leviParabolicTransitivity` gives `i_{P_x} ≅ i^S_{Q_x} ⋙ i_{P_μ}` and the
   same for `y`.
3. `i_{P_μ}` is exact (published `leviParabolicFunctorsExact`). The finite-length
   statement gives a composition series of `i_{P_x} ρ`, hence finite length
   (`hasFiniteLength_of_hasCompositionSeriesLength`, through the published
   `repLength_eq_of_hasSimpleFactors` and Mathlib's `Module.length_ne_top_iff`). Every
   subquotient `X` of `i^S_{Q_x} ρ` has `i_{P_μ} X` a subquotient of
   `i_{P_μ} i^S_{Q_x} ρ ≅ i_{P_x} ρ`, so of finite length.
   `haveSameJordanHolderFactors_map_of_mapsShortExactIntertwiners` (module
   `ExactFunctorJordanHolderTransport`) transports the matching through `i_{P_μ}`.
4. The published `haveSameJordanHolderFactors_transport` moves it along the two
   transitivity isomorphisms.
