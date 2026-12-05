# The tangent dimension of the Harris CM moduli problem

`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmTangentDimension` proves
`CMTangentDimensionStatement`. Under its division and chart hypotheses, take
any small level `U`, any field \(\kappa\) over \(F\), and any moduli class
`x` over \(\operatorname{Spec}\kappa\). The proof gives a finite-dimensional
\(\kappa\)-vector space \(W\) of dimension \(n-1\) and bijections from the
tangent fibres at `x` to \(\operatorname{Hom}_{\kappa}(W,\kappa^k)\) for
all \(k\). The bijections commute with every \(\kappa\)-linear map on the
coefficients.

## Proof

`cmTangentFormsStatement` chooses a representative of the action class of
`x` satisfying the normalized determinant and dimension condition. With
the constant deformation as origin, it identifies the tangent fibres
with Rosati-balanced symmetric bilinear forms on the representative's
Lie covectors, valued in \(\kappa^k\). The comparison sends pullback
along the first-order test map to postcomposition of forms by the
corresponding coefficient map.

`cmTangentDimensionStatement_of_forms_and_rank` takes \(W\) to be
`cmFieldLieCotangent` of that representative. This is the tensor square
of its Lie covectors modulo the symmetry and Rosati balance relations.
The quotient is finite-dimensional, and the inverse of `homEquivForms`
sends each form to the induced linear map out of \(W\).
`homEquivForms_symm_natural` transfers the coefficient comparison to
postcomposition on these linear maps. The theorem `cmFieldLieCotangentRank`
applies the rank calculation to the same representative and gives
\(\dim_\kappa W=n-1\).

## Sources

- K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*,
  thesis revision of 14 March 2021, Corollary 2.2.4.10 and equation
  (2.2.4.11), printed p. 159 (PDF p. 187), and Corollary 2.2.4.12,
  printed pp. 159–160 (PDF pp. 187–188). These give the description of
  liftings by maps from the cotangent quotient and the dimension formula.
  [Revised thesis](https://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf)
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple
  Shimura Varieties* (2001), §I.7, printed p. 53 (PDF p. 61), and §III.1,
  printed pp. 90–92 (PDF pp. 98–100). The signatures and the trace
  identity in Lemma III.1.2(3) give the input to the rank calculation.
  Section III.1 also supplies the small-level moduli problem.
