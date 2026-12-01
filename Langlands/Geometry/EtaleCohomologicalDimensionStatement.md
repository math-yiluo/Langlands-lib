# Cohomological dimension of a scheme of finite type over a separably closed field

This file states, and does not prove, Artin's bound `cd(X) ≤ 2 dim X` on the étale
cohomology of a scheme of finite type over a separably closed field. The statement uses the
Library's small-étale cohomology with module coefficients.

## The statement

`Langlands.Geometry.EtaleDerivedSections.TorsionCohomologicalDimensionStatement`, in universe
`u`, is the proposition: for

- a separably closed field `K` (`[Field K] [IsSepClosed K]`, `K : Type u`);
- a scheme `X : Scheme.{u}` with a morphism `a : X ⟶ Spec K` that is locally of finite type
  and quasi-compact, so that `X` is of finite type over `K`;
- a natural number `d` with `topologicalKrullDim X ≤ d`, the Krull dimension of the
  underlying topological space of `X` (this is `⊥` when `X` is empty);
- a commutative ring `R : Type u` and a sheaf `F : ModuleSheaf X R` of `R`-modules on the small
  étale site of `X`;
- a nonzero natural number `N` with `N • 𝟙 F = 0`, so that `F` is killed by `N`;

and every degree `q > 2 d`, the module `(cohomology X R q).obj F` is a subsingleton, that is,
`H^q(X_ét, F) = 0`.

`ModuleSheaf X R` and `cohomology X R q` are those of
`Langlands.Geometry.EtaleDerivedSections`. `cohomology X R q` is the `q`-th right derived
functor of the global sections functor on sheaves of `R`-modules on Mathlib's small étale site
`X.smallEtaleTopology`. It is computed by injective resolutions in the category of sheaves of
`R`-modules.

## Sources

- J. S. Milne, *Étale cohomology*, Princeton Mathematical Series 33 (1980), Chapter VI, §1,
  Theorem 1.1, printed p. 221 (one-based PDF p. 235): "If `X` is a scheme of finite-type over
  a separably closed field `k`, then `cd_ℓ(X_et) ≤ 2 dim(X)`." On the same page,
  `cd_ℓ` is defined as the smallest `n` such that `H^i(X_E, F) = 0` for all `i > n` and all
  `ℓ`-torsion sheaves `F`. The theorem places no restriction on `ℓ`. Registered as
  `milne-1980-etale-cohomology`, SHA-256
  `0a2f02682f82db8385e4dc6c77c7113900b11d6c313f34f8b354a3a9a391d232`.
- M. Artin, SGA 4, Exposé X, *Dimension cohomologique : premiers résultats*, Corollaire 4.3,
  Exposé page 14, original page 56 of SGA 4 Tome 3 (Lecture Notes in Math. 305, 1973;
  one-based PDF p. 59 of the registered scan): for `X` of finite type and of dimension `n`
  over a field `k` and `ℓ ≠ char k`, `cd_ℓ X ≤ 2n + cd_ℓ k`. When `k` is separably closed,
  `cd_ℓ k = 0`. Registered as `sga4-1973-tome3-deligne-xvii-original-scan`, SHA-256
  `702fa23766ccec841d31ce0f21dfaacff8d8d31d4153de386587a27a4c01107a`.

## Relation to the sources

- *Coefficients killed by `N`.* A sheaf of abelian groups killed by `N = ∏ ℓᵢ^{eᵢ}` is the
  finite direct sum of its `ℓᵢ`-primary parts. Each part is an `ℓᵢ`-torsion sheaf, so Milne's
  theorem applies to it, and cohomology commutes with finite direct sums. Torsion sheaves that
  are not killed by a single integer are not covered by this statement.
- *Module coefficients.* The sources state the bound for sheaves of abelian groups. Here the
  derived functors are taken in sheaves of `R`-modules. The two agree because an injective
  sheaf of `R`-modules is acyclic for the global sections of its underlying abelian sheaf. This
  file does not prove that comparison.
- *Finite type and dimension.* Finite type over `K` is expressed by the two Mathlib classes
  `LocallyOfFiniteType a` and `QuasiCompact a`. Both sources use `dim X`, the Krull dimension
  of the underlying space, which is `topologicalKrullDim X` here. The statement takes an upper
  bound `d` for it, which is equivalent to the sharp form.
- *Site.* The sources use the étale site of `X`, and the small étale site
  `X.smallEtaleTopology` is the standard choice for the bound.

## Use in the Library

`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmHarrisKottwitzCohomologyDegreeBound_of_inputs`
(`HarrisTaylorCMCohomologyDegreeBoundReduction.lean`) applies the statement with `u = 0` to the
torsion stages of the cohomology of the Harris CM levels over `F̄`.

The `weil-conjectures` dependency proves the bound for sheaves of abelian groups,
`AlgebraicGeometry.Scheme.subsingleton_H_of_two_mul_lt_of_isSepClosed`
(`WeilConjectures/AlgebraicGeometry/Sites/CohomologicalDimension.lean`), but with Mathlib's
`Sheaf.H` and coefficients in the larger universe `AddCommGrpCat.{u+1}`. The statement here is
in terms of the Library's `EtaleDerivedSections.cohomology` in universe `u`.
