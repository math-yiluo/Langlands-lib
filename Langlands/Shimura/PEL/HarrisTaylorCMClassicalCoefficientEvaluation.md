# Evaluation of the finite and integral Betti coefficients on contractible opens

Let `O` be a contractible open of the complex points `Xcl` of the level `U`, and let `x`
be a point of the uniformization copy `j` lying over the component open of `O`. The
module uses the compatible sections `cmHarrisCoefficientOpenSection` and the based lifts
`cmHarrisCoefficientOpenBasedLift` of
`Langlands.Shimura.PEL.HarrisTaylorCMClassicalCoefficientCharts`.

All three declarations take the parameters of the Harris coefficient covers
`cmHarrisComplexCoefficientEtaleDiagram`: the unitary data `D`, the charts `C`, the
statement hypotheses of the Weil-level tower (`preservation` through `htor`), the
representability `q`, the complex uniformization `u`, the small level `U`, the
representation `ρ` over a number field `K`, the finite place `p`, and the hypotheses
`existence`, `geometry` and `hRigid` (existence and geometry of relative dual schemes and
coarse rigidity at the level `U`). The open `O` must be a `ContractibleSpace`.

- `cmHarrisTopologicalCoefficientOnOpenConstantIso O j x i`: the restriction to `O` of the
  `i`-th analytic torsion coefficient sheaf (`cmHarrisComplexTopologicalCoefficientSystem`)
  is isomorphic to the constant sheaf on `O` with value the `i`-th coefficient module.
  It composes the comparison `cmHarrisComplexTopologicalCoefficientSystemAssociatedIso`
  with the associated sheaf of the covering torsor and
  `topologicalAssociatedRestrictionConstantIso` for the section at stage `i`.
- `cmHarrisBettiCoefficientEvaluation_bijective O j x i`: evaluation of finite Betti
  coefficient sections (`cmHarrisBettiCoefficientSections`) on the component open at the
  image of `x` in the `i`-th fine quotient is bijective.
- `cmHarrisIntegralBettiEvaluation_bijective O j x`: under `LocallyConnectedSpace C.Domain`,
  evaluation `cmHarrisIntegralBettiEvaluation` of the integral Betti sections on the
  component open at `x` is a bijection onto the transported integral lattice.

## Proofs

For the finite statement, `topologicalAssociatedSectionsEvaluationIso` evaluates the
associated sections over `O` at the based lift. `cmHarrisClassicalAssociatedSectionsIso`
identifies these sections with the product over all copies of the finite Betti section
modules. On the copy `j` this evaluation at the based lift is evaluation of the Betti
section at the image of `x` (`cmHarrisClassicalAssociatedSectionsIso_hom_apply` and
`topologicalAssociatedSectionsEvaluationIso_hom_apply`). Surjectivity follows by taking
the `j`-th component of a preimage. For injectivity, two Betti sections with equal values
are placed in the copy `j` and extended by zero in the other copies (`Pi.single j`);
their preimages have equal evaluations, so they are equal.

The integral statement is `cmHarrisIntegralBettiEvaluation_bijective_of_finite` applied
to the finite statement at every stage.

## Source

M. Harris and R. Taylor, *The geometry and cohomology of some simple Shimura varieties*,
2001, §III.2, printed pp. 94–96: for each `i`, the `i`-th torsion coefficient sheaf at a
level is constructed from the reduction `Λ/ℓ^iΛ` of a lattice `Λ` stable under the level
and a finite étale cover of the Shimura variety at a smaller level, through whose deck
group the action of the level on that reduction factors. The statements of this module (constancy on
contractible opens of the analytic coefficient sheaves and bijectivity of evaluation of
Betti coefficient sections) are derived from that construction and the Library's
topological torsor trivializations; they are not stated in the source.
