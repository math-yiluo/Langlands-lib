# Semiabelian Néron reduction of Jacobians of curves with a semistable model

The module `Langlands.AbelianScheme.SemistableJacobianNeronProof` proves
`Langlands.AbelianScheme.SemistableJacobianNeronStatement` in every universe `u`
by the theorem `Langlands.AbelianScheme.semistableJacobianNeron`.
[Statement](SemistableJacobianNeronStatement.md)

The statement says: let `V` be a discrete valuation ring with fraction field
`K`, let `x : X ⟶ Spec V` be a semistable curve with normal stalks, let
`c : C ⟶ Spec K` be its generic fibre (through a pullback square with
`i : C ⟶ X`) with `IsSmoothProperCurve c`, and let `J` be an abelian scheme
over `Spec K` with `F : C ×_K C ⟶ J` such that `IsAlbanese c J F`. Then `J`
has a Néron model `N` over `V` with `N.HasGeometricSemiabelianReduction`.

## Proof

The proof is one application of the implication
`semistableJacobianNeronReduction`, which proves

`NeronModelExistenceStatement → SemiabelianModelNeronStatement →
 SemistableJacobianSemiabelianModelStatement → SemistableJacobianNeronStatement`

[Reduction](SemistableJacobianNeronReduction.md), to the three Library
theorems that prove its hypotheses:

- `neronModelExistence` (module `Langlands.AbelianScheme.NeronModelExistence`)
  proves `NeronModelExistenceStatement`: every abelian variety over `K` has a
  Néron model over `V`. [Existence](NeronModelExistence.md)
- `semiabelianModelNeron` (module
  `Langlands.AbelianScheme.SemiabelianModelNeronProof`) proves
  `SemiabelianModelNeronStatement`: if an abelian variety over `K` has a
  smooth, separated, quasi-compact commutative group model `G` over `V` with
  `G.HasGeometricSemiabelianReduction`, then every Néron model of it has
  geometric semiabelian reduction. [Semiabelian model](SemiabelianModelNeronProof.md)
- `semistableJacobianSemiabelianModel` (module
  `Langlands.AbelianScheme.SemistableJacobianSemiabelianModelProof`) proves
  `SemistableJacobianSemiabelianModelStatement`: under the hypotheses above,
  `J` has such a group model `G` (the Picard identity component of `x`).
  [Group model](SemistableJacobianSemiabelianModelProof.md)

Given the data of the statement, the reduction takes `G` from the third
theorem, a Néron model `N` of `J` from the first, and concludes
`N.HasGeometricSemiabelianReduction` from the second.

## Relation to the sources

The argument is the one in Bosch, Lütkebohmert and Raynaud, *Néron Models*
(1990), registered as `bosch-lutkebohmert-raynaud-1990-neron-models`, §7.4,
discussion after Theorem 1 (printed pp. 181–182): `Pic⁰_{X/V}` is a smooth,
separated group model of the Jacobian with semiabelian special fibre (§9.4,
Theorem 1, printed p. 259, and §9.2, Example 8, printed pp. 246–247), so the
Néron model has semiabelian reduction by §7.4, Proposition 3 (printed
pp. 182–183). The statement itself is cited from §9.7, Corollary 2 (printed
p. 287); that route, through the identity component of the Néron model, uses
the normality of `X`. The §7.4 argument does not need normality; in the Lean
proof the hypothesis `HasNormalStalks X` is passed on to
`SemistableJacobianSemiabelianModelStatement`, whose statement includes it.
