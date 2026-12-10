# Finite dimensionality of λ-adic cohomology of lisse reduction systems: proof

The module `Langlands.Geometry.LambdaAdicCohomologyFinite` proves the proposition
`Langlands.Geometry.LambdaAdicRealization.CohomologyFiniteDimensionalStatement` of the module
`Langlands.Geometry.LambdaAdicComparisonInputs`. Its theorem
`Langlands.Geometry.LambdaAdicRealization.cohomologyFiniteDimensionalStatement` has type
`CohomologyFiniteDimensionalStatement.{u}`, with the single universe parameter `u`.

The statement is as follows. Let \(k\) be a finite field with algebraic closure \(\Omega\), and
let \(\mathcal O\) be a complete discrete valuation ring of characteristic zero with finite
residue field of characteristic \(\ell\), where \(\ell \ne \operatorname{char} k\). Let \(K\) be
the fraction field of \(\mathcal O\). For every proper separated scheme \(X\) of finite type over
\(\Omega\), every lisse reduction system \(S\) on \(X\) and every \(i\),
`lambdaSpace K (S.obj ⋙ cohomology X 𝒪 i)` is a finite-dimensional \(K\)-vector space. This space
is \(K \otimes_{\mathcal O} \lim_n H^i(X_{ét}, S_n)\).

Lean's axiom inspection of the theorem reports `propext`, `Classical.choice` and `Quot.sound`.

## Source

Deligne, SGA 4½, *Rapport sur la formule des traces*, 2.10–2.11, printed pp. 84–85
(`deligne-1977-sga4-half-cohomologie-etale`). For \(X\) separated of finite type over an
algebraically closed field, \((\lim_n H^q_c(X, F' \otimes \mathbb Z/\ell^n)) \otimes \mathbb Q_\ell\)
is finite-dimensional. The same holds for \(E_\lambda\)-sheaves, with \(\mathcal O_\lambda\) and
\(\mathcal O_\lambda/\pi^n\) in place of \(\mathbb Z_\ell\) and \(\mathbb Z/\ell^n\). For proper
\(X\), compactly supported cohomology is ordinary cohomology. The finiteness of the limit
follows Milne, *Étale Cohomology*, Chapter V, Lemma 1.11 (`milne-1980-etale-cohomology`).

## The implemented proof

1. **Uniformizer and ramification.** Choose a uniformizer \(\varpi\), so that
   \(\mathfrak m = (\varpi)\) (`IsDiscreteValuationRing.irreducible_iff_uniformizer`). The
   image of \(\ell\) in \(\mathcal O\) is nonzero, since \(\mathcal O\) has characteristic zero.
   It lies in \(\mathfrak m\), because the residue field has characteristic \(\ell\). Hence
   \(\ell\) is associated to \(\varpi^e\) for some \(e\)
   (`IsDiscreteValuationRing.associated_pow_irreducible`), and \(e > 0\) because \(\ell\) is not
   a unit. Since \((\ell) \le \mathfrak m\) and \(\mathfrak m^e = (\ell)\), the
   \(\mathfrak m\)-adic completeness of \(\mathcal O\) gives \(\ell\)-adic completeness
   (`Langlands.Cohomology.DivisibleSystem.isAdicComplete_of_le_of_pow_le`).
2. **The lisse system as a \(\varpi\)-power system.** By `LisseReductionStalk.isPowerCokernelSystem`,
   each transition \(S_m \to S_n\) is a cokernel of \(\varpi^{n+1}\). By
   `LisseReductionStalk.exact_pow_smul`, multiplication by \(\varpi^\alpha\) and by
   \(\varpi^\beta\) is exact on \(S_k\) when \(\alpha + \beta = k + 1\). This exactness comes
   from the clause of `IsLisseReductionSystem` making each level étale-locally finite free over
   its quotient ring, not from local constancy alone.
3. **An \(\ell\)-divisible system.** `PowerReductionDivisible.towerDivisibleSystem` turns these
   data into an \(\ell\)-divisible system \(T\) on `PowerReductionDivisible.tower ϖ S.obj e`.
   That tower is the interpolated system `refinedPowerSystem ϖ S.obj` at the multiples of \(e\).
4. **Finite stages.** Each stage of \(T\) is zero or isomorphic to some \(S_k\)
   (`PowerReductionDivisible.refinedPowerSystem_obj_cases`). In the first case its cohomology is
   zero, since `cohomology` is additive. In the second case \(S_k\) is finite locally constant
   (`LisseReductionStalk.isFiniteLocallyConstant`), and its cohomology is finite by
   `Langlands.Cohomology.properEtaleFiniteness` applied to the proper morphism
   \(X \to \operatorname{Spec}\Omega\). The field \(\Omega\) is algebraically closed, hence
   separably closed.
5. **Finite generation.** `Langlands.Cohomology.DivisibleSystem.etaleAdicFiniteGenerationStatement`
   then shows that \(\lim_m H^i(X, T_m)\) is a finitely generated \(\mathcal O\)-module. Its
   instance arguments `HasDerivedCategory` are supplied by `HasDerivedCategory.standard`.
6. **Transport and base change.** `PowerReductionDivisible.towerLimitIso` identifies
   \(\lim_n H^i(X, S_n)\) with \(\lim_m H^i(X, T_m)\), so the former is a finite
   \(\mathcal O\)-module. Its base change to \(K\) is then finite-dimensional
   (`Module.Finite.base_change`).

The proof does not use the hypotheses \(\operatorname{char} k \ne \ell\) or that \(K\) is the
fraction field of \(\mathcal O\). It uses only that \(\Omega\) is algebraically closed and that
\(X \to \operatorname{Spec}\Omega\) is proper.

## Supporting modules

- `Langlands.Geometry.EtaleRestrictionStalk`: stalks of restrictions along étale morphisms, and
  stalks of étale locally constant sheaves.
- `Langlands.Geometry.EtaleStalkExact`: zero objects, exactness and epimorphisms of étale module
  sheaves, checked at geometric stalks.
- `Langlands.Cohomology.DivisibleSystem.PowerReductionDivisible`: \(\ell\)-divisible systems from
  \(\varpi\)-power reduction systems.
- `Langlands.Geometry.LisseReductionStalk`: properties of lisse reduction systems.
