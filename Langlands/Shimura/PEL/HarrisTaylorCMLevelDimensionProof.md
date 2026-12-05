# The relative dimension of the Harris CM level schemes

`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmLevelRelativeDimension` proves
`CMLevelRelativeDimensionStatement` (`HarrisTaylorCMLevelDimensionStatement.lean`). Assume that
`A` is a division algebra, and that `3 ≤ n` or `E` has a real place other than
`C.distinguished`. Let `U` be a small level and `R : CMLevelRepresentation … U` a representing
scheme \(S_U\) of the Harris CM moduli problem at `U`. Then the structure morphism
`R.base.obj.hom : S_U ⟶ Spec F` satisfies `SmoothOfRelativeDimension (n - 1)`.

The theorem takes the same variables and named prerequisite hypotheses as the statement,
written "…" here. It assumes nothing further.

## Proof

The proof applies two theorems from the Library:

- `cmLevelRelativeDimensionStatement_of_cmTangentDimensionStatement`
  (`HarrisTaylorCMLevelDimensionReduction.lean`) shows that `CMTangentDimensionStatement …`
  implies `CMLevelRelativeDimensionStatement …`. Smoothness of \(S_U\) is part of the
  representing data. The relative dimension of the standard smooth charts at each point is
  read off from the first-order lifts of the residue-field point, which Yoneda identifies
  with the tangent fibres of the moduli problem.
- `cmTangentDimension` (`HarrisTaylorCMTangentDimensionProof.lean`) proves
  `CMTangentDimensionStatement …`. At every small level and every point over a field
  \(\kappa\) over \(F\), the tangent fibres are \(\operatorname{Hom}_\kappa(W,\kappa^k)\),
  naturally in the coefficients, for a \(\kappa\)-vector space \(W\) of dimension \(n-1\).

## Sources

- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
  (2001), §III.1, printed pp. 90–92 (PDF pp. 98–100). This section defines the small-level
  moduli problem. On printed p. 91 (PDF p. 99) it says that for sufficiently small level the
  problem is represented by a smooth projective scheme over \(F\). On printed p. 92 (PDF
  p. 100) it describes the complex points, which gives the dimension \(n-1\)
  (`HarrisTaylorCMLevelDimensionStatement.md`).
- K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, thesis revision of
  14 March 2021, Corollary 2.2.4.10, printed p. 159 (PDF p. 187), and Corollary 2.2.4.12,
  printed pp. 159–160 (PDF pp. 187–188). These describe first-order liftings by maps out of
  a cotangent quotient and give the dimension formula. The proof above follows this
  deformation-theoretic route.
  [Revised thesis](https://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf)
