# Toral charts over the separable closure from conjugators over `K`

The module `Langlands.Endoscopy.Weighted.SplittingFieldChart` turns a
conjugator over a field `K` that puts a rational Lie vector on the pinned torus
into the data over the separable closure `Ω` of `F` used by the toral chart
results of the Library. Throughout, `φ : Ω ≃ₐ[F] K`, `P` is a Galois pinning
of `G` over `K` and `sepPin φ P` its lift to `Ω`
(`Langlands.Endoscopy.Weighted.SplittingFieldLift`).

## Moving conjugators

- `sepPoint φ g` is the point `g` of `G` over `K` moved to `Ω` by `φ.symm`.
- `adjoint_sep`: moving `Ad(g)(V_K)` to `Ω` gives `Ad(sepPoint φ g)(V_Ω)` for a
  rational vector `V` (by `adjoint_naturality` and `lieKernelMap_comp`).
- `atTorus_sep`: if `Ad(g)(V_K) = DiagramLieCoverTorus.vec P U`, then
  `Ad(sepPoint φ g)(V_Ω)` is the chart vector of `sepValues φ P U`
  (by `vec_sep` of `Langlands.Endoscopy.Weighted.SplittingFieldVector`).

## Stable classes and tori

- `sepToral φ P U` is the toral point `sepValues φ P U` written in the
  characters of the lifted pinning, and `sepTangent φ P U` the tangent vector
  of the lifted pinned torus realizing it; `toralCoordinate_eq` unfolds a toral
  coordinate (by `rfl`), and `sepTangent_target` computes the image of
  `sepTangent φ P U` in the Lie algebra of `G`.
- `mem_stableToralClass_sep`: a rational vector put on the pinned torus over
  `K` at `U` lies in `stableToralClass (sepPin φ P) (sepToral φ P U)`, with
  witnesses `sepTangent φ P U` and `sepPoint φ g`.
- `toralRegular_sep`: regularity of `U` gives regularity of `sepToral φ P U`,
  since the root datum equivalence `sepDatum φ P` matches the roots
  (`RootPairing.Hom.root_weightMap_apply`).
- `sep_torus` (characteristic zero, `G` locally of finite type): for regular
  `U` there are a torus `T` over `F`, a maximal torus `j : T → G` representing
  the centralizer of `V`, and an isomorphism `c : T_Ω ≅ (P.torus)_Ω` with
  `ConjugatesTori Ω j P.inclusion (sepPoint φ g) c`. This is
  `regularToralStabilizer` applied over `Ω`, which is an algebraic closure of
  `F` in characteristic zero.
- `sep_chart`: given a group `Γ`, a map `r : Γ → Aut` of the root datum, a map
  `π` from the absolute Galois group of `F` to `Γ`, and the pinned chart
  condition `PinnedChart univ r π (sepPin φ P) (sepDatum φ P).weightEquiv`,
  the characters pulled back along `c` form a toral chart
  `ToralChart univ r π (sepValues φ P U) ((sepDatum φ P).weightEquiv.trans
  (chartPullback c))`. This is `conjugateToralChart`, with the conjugation
  hypothesis supplied by `kernelBaseChangeEquiv_symm_adjoint_extend` and
  `sepTangent_target`.

## Centralizer vectors

- `isSplitTorus_of_iso`: a torus identified over `Ω` with the pinned torus is
  split over `Ω`.
- `adjoint_injective`: the adjoint action of a point is injective.
- `extend_eq_chartVector`: if moreover `Ad(g)(V_K) = vec P U` and `c` is
  induced by `sepPoint φ g` as above, then `V_Ω` is the chart vector of
  `sepValues φ P U` for the torus `T` in the pulled-back chart. Both sides are
  carried by `Ad(sepPoint φ g)` to the same vector, by `atTorus_sep` and
  `ConjugatesTori.adjoint_chartVector`.

The arrangement follows the proof of `localStabilizerChart` in
`Langlands.Endoscopy.Weighted.LocalStabilizerChartProof`, which builds toral
charts over the separable closure from `toralConjugation` and
`conjugateToralChart` in the same way.
