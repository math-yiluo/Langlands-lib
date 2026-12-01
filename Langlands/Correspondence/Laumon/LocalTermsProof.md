# Well-defined local terms on curves

Module `Langlands.Correspondence.Laumon.LocalTermsProof`, namespace `Langlands.Henniart.Laumon`.
It proves `localTermsStatement : LocalTermsStatement`, the statement in
`Langlands.Correspondence.Laumon.EulerPoincare` that the local terms of G. Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*,
Publ. Math. IHÉS 65 (1987), (2.2.1), pp. 155–156, are well defined.

The setting is that of the statement. `k` is a finite field and `ℓ` a prime with
`ℓ ≠ char(k)`. The coefficient field is `E = PadicAlgCl ℓ`, a fixed algebraic closure `ℚ̄_ℓ`
of `ℚ_ℓ`. `X` is a smooth, integral, separated curve of finite type over `k`
(`SmoothOfRelativeDimension 1`, `IsIntegral`, `IsSeparated`, `LocallyOfFiniteType` and
`QuasiCompact`). Laumon (2.2.1) takes `X` connected and smooth over `k`; a connected smooth
curve is integral, so this is Laumon's setting.
`K` is a bounded constructible complex on `X` with `ℚ̄_ℓ` coefficients (an object of
`Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧`), and the lisse sheaves of the last clause have
coefficients in `E` as well. In this setting the statement asserts:

- the generic geometric stalks of the cohomology sheaves `𝓗^i K` are finite-dimensional;
- the four signed sums defining `r(K)`, `s_z(K)`, `r_z(K)` and `χ_c(X_k̄, K)` have finitely many
  nonzero terms (`χ_c(X_k̄, K)` is built from `compactCohomologyDimension`, the dimensions of
  the compactly supported cohomology `H^n_c(X_k̄, K)` of the Weil realization of `K` on the
  geometric fibre `X_k̄`);
- every `𝓗^i K` is lisse on some nonempty open;
- on any nonempty open where `𝓗^i K` is lisse, its Swan term `sheafSwan` at every point equals
  `lissePointSwan` computed on that open;
- on a nonempty open where every `𝓗^i K` is lisse, `r_z(K) = r(K)` and `s_z(K) = 0` at each
  closed point `z` of the open;
- the set of closed points `z` with `a_z(K) ≠ 0` is finite;
- for a lisse sheaf on a nonempty open and a closed point `z` of `X`, a completion choice at `z`
  exists, and `lissePointSwan` at `z` equals the `completionSwan` of every completion choice.

## Proof

`localTermsStatement_of_inputs` (`LocalTermsReduction`) derives `LocalTermsStatement` from the
four propositions of `LocalTermsInputs`, which quantify over the same `k`, `ℓ` and `X` as above.
Each is proved in its own module:

- `LisseStalkDimensionStatement`: `lisseStalkDimension` (`LisseStalkDimension`). If `𝓗^i K` is
  lisse on an open `U`, then at every closed point `z ∈ U` the geometric stalk dimension
  `stalkDimension` in degree `i` equals the dimension of the generic geometric stalk of `𝓗^i K`.
- `PointCompletionChoiceExistenceStatement`: `pointCompletionChoiceExistence`
  (`PointCompletionChoiceExistence`). Completion choices exist at closed points.
- `CompletionSwanIndependenceStatement`: `completionSwanIndependence`
  (`CompletionSwanIndependence`). The Swan conductor at a closed point does not depend on the
  completion choice.
- `UnramifiedCompletionSwanStatement`: `unramifiedCompletionSwan` (`UnramifiedCompletionSwan`).
  For a lisse sheaf on a nonempty open `U` and a closed point `z ∈ U`, `completionSwan` is zero
  for every completion choice at `z`.

The theorem applies `localTermsStatement_of_inputs` to these four proofs.
