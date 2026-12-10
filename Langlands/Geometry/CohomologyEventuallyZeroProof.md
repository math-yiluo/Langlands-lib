# Vanishing of λ-adic cohomology in large degrees

`cohomologyEventuallyZero` proves `CohomologyEventuallyZeroStatement` (module
`Langlands.Geometry.LambdaAdicComparisonInputs`). The statement fixes a finite field \(k\)
with algebraic closure \(\Omega\), a complete discrete valuation ring \(\mathcal O\) of
characteristic zero with finite residue field of characteristic \(\ell\ne\operatorname{char}k\),
and its fraction field \(K\). Let \(X\) be a proper separated finite-type
\(\Omega\)-scheme and \(S\) a lisse reduction system on \(X\). The statement says that there is
an \(N\) such that
\(K\otimes_{\mathcal O}\varprojlim_n H^i(X_{\mathrm{ét}},S_n)\) (`lambdaSpace`) is zero for
every \(i\ge N\). The proof takes \(N=2d+1\), where \(d\) bounds the dimension of \(X\). It
uses neither properness nor the stalk clause of `IsLisseReductionSystem`.

## Auxiliary results

- `sheafHom_nsmul_app`: for sheaves with values in a preadditive category, the sections of
  \(m\cdot f\) over \(U\) are \(m\) times the sections of \(f\). The proof is induction on
  \(m\) with `Sheaf.Hom.add_app`.
- `nsmul_id_eq_zero_of_moduleLiftSheaf`: let \(T\) be an étale sheaf of \(R\)-modules. If
  \(N\) kills the underlying abelian sheaf lifted one universe up (`moduleLiftSheaf`, module
  `Langlands.Cohomology.EtaleFiniteness.ModuleSheafLift`), then \(N\) kills \(T\). This is
  checked on sections: the sections of the lift are `ULift` of the sections of \(T\).
- `isFiniteLocallyConstant_of_isLisse`: let \(\mathcal O\) be a Noetherian local ring with
  finite residue field. Then every level of a lisse reduction system satisfies
  `IsFiniteLocallyConstantEtaleSheaf` (module
  `Langlands.Cohomology.EtaleFiniteness.ProperStatement`). The first clause of
  `IsLisseReductionSystem` gives the trivializations, and their value
  \((\mathcal O/\mathfrak m^{n+1})^r\) is finite by Mathlib's instance for quotients of a
  Noetherian local ring with finite residue field.
- `exists_topologicalKrullDim_le`: a scheme of finite type over a field has
  `topologicalKrullDim` at most some natural number \(d\). This is the package theorem
  `AlgebraicGeometry.topologicalKrullDim_lt_top_of_finiteType` (weil-conjectures), with a
  case split on `WithBot ℕ∞`.
- `subsingleton_lambdaSpace`: let \(D\) be a diagram of zero modules indexed by
  \(\mathbb N^{\mathrm{op}}\). Then \(K\otimes_{\mathcal O}\varprojlim D\) is zero. The limit
  is a zero object, since its identity is determined by its projections, which land in zero
  objects. A tensor product with a zero module is zero, by induction on tensors.

## The proof

Choose \(d\) with \(\dim X\le d\) and fix \(i\ge 2d+1\). By `subsingleton_lambdaSpace` it
suffices that \(H^i(X_{\mathrm{ét}},S_n)=0\) for every \(n\).

1. \(X\) is quasi-compact. Each \(S_n\) is finite locally constant, so
   `moduleLiftSheaf_properties` (module `Langlands.Cohomology.EtaleFiniteness.ModuleSheafLift`)
   gives \(N\ne 0\) killing its lifted abelian sheaf.
2. By `nsmul_id_eq_zero_of_moduleLiftSheaf`, \(N\) kills \(S_n\) itself.
3. `torsionCohomologicalDimension` (module `Langlands.Geometry.EtaleCohomologicalDimensionProof`;
   Artin's bound \(\operatorname{cd}(X)\le 2\dim X\), SGA 4, Exposé X, Corollaire 4.3) applies to the separably
   closed field \(\Omega\), the structure morphism of \(X\), the bound \(d\) and \(N\). It gives
   \(H^i(X_{\mathrm{ét}},S_n)=0\), because \(2d<i\).
