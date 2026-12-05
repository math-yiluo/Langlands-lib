# Acyclicity and finiteness on the vertex-star cover of a complex Harris level

`Langlands.Shimura.PEL.HarrisTaylorCMFiniteCoverAcyclicity` works on the space
`X_U(ℂ)` of complex points of a level of the Harris CM tower, with a complex
uniformization `u` (`CMHarrisComplexUniformization`) giving `X_U(ℂ) ≅ I × Sh_U(ℂ)`
through `CMHarrisComplexUniformization.baseChangedHomeomorph`. A finite
triangulation `T` of `X_U(ℂ)` (`Langlands.Topology.FiniteTriangulation`) has the
open stars of its vertices as a finite open cover, and
`finiteOpenCoverCochains T.vertexOpenStar hT R` is its Čech cochain functor
(`Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms`); the results about this
cover assume `[T2Space X_U(ℂ)]`. A sheaf is good for this
cover when every term functor of the cochain functor has vanishing higher right
derived functors on it (`ComplexDerivedComparison.TermAcyclic`). The
acyclicity results take the Library statement
`ContractibleConstantSheafAcyclicityStatement` as the hypothesis `vanishing`:
constant module sheaves on contractible, strongly locally contractible,
paracompact Hausdorff spaces have no higher ordinary cohomology.

The declarations about the coefficient sheaves and the integral sections take the
parameters of the Harris coefficient systems on a level (the first and the fifth
declaration below use only those among them that they mention): the
unitary data `D`, the charts `C`, the statement hypotheses of the Weil-level tower
(`preservation` through `htor`), the representability `q`, the complex uniformization `u`,
the small level `U`, the representation `ρ` over a number field `K`, the finite place `p`,
and the hypotheses `existence`, `geometry` and `hRigid` (existence and geometry of
relative dual schemes and coarse rigidity at the level `U`).

## Main declarations

- `cmHarrisComplexProjection_surjective`: the projection from
  `X × G(𝔸_f)` (with `X` the Harris domain `C.Domain`) to `Sh_U(ℂ)` is surjective.
- `cmHarrisCoefficientComponentOpen_exists_lift O y`: for a point `y` of an open
  `O` of `X_U(ℂ)`, some point of `X × G(𝔸_f)` projects into the open of `Sh_U(ℂ)`
  induced by `O` on the copy of `I` that contains `y`
  (`cmHarrisCoefficientComponentOpen`).
- `cmHarrisTopologicalCoefficient_termAcyclic vanishing T hT i`: every torsion
  coefficient sheaf `(cmHarrisComplexTopologicalCoefficientSystem …).obj i` on
  `X_U(ℂ)` is good for the vertex-star cover over the coefficient ring
  `HarrisCoefficientIntegers K p`.
- `cmHarrisReplicatedBetti_termAcyclic vanishing T hT`: the sheaf on `X_U(ℂ)` that
  is the rational Betti local system `cmHarrisLocalSystem D C ρ U` on every copy of
  `Sh_U(ℂ)` (`DiscreteProductModuleSheaf.replicatedSheaf`) is good for the
  vertex-star cover over `K`. It assumes `[LocallyConnectedSpace C.Domain]`.
- `cmHarrisBettiLattice_moduleFinite g`: every transported Harris lattice
  `cmHarrisBettiLattice D ρ p U g` is a finitely generated module over the
  coefficient ring.
- `cmHarrisIntegralSections_moduleFinite T k α`: the sections of the integral
  coefficient sheaf `cmHarrisTopologicalIntegralCoefficientSheaf` (the limit of
  the torsion coefficient sheaves) over every tuple intersection of vertex stars
  form a finitely generated module. It assumes `[LocallyConnectedSpace C.Domain]`.

## Proof

By `termAcyclic_vertexStars` and `termAcyclic_vertexStars_of_isZero`
(`Langlands.Cohomology.SiteCech.FiniteOpenCoverComparison`), it suffices to
show that, on each nonempty tuple intersection `V` of vertex stars, the sheaf
restricted to `V` has no higher cohomology. Such a `V` is contractible, strongly
locally contractible and paracompact (`vertexStarIntersection_properties`).

For a torsion coefficient sheaf, a point of `V` lifts by
`cmHarrisCoefficientComponentOpen_exists_lift`. On the contractible open `V` the
sheaf is then constant: this is `cmHarrisTopologicalCoefficientOnOpenConstantIso`
(`Langlands.Shimura.PEL.HarrisTaylorCMClassicalCoefficientEvaluation`), which
trivializes the associated finite torsor at the lift. The hypothesis `vanishing`
then applies.

For the replicated Betti sheaf, `V` is preconnected, so the label
`x ↦ (e x).1` in `I` is constant on `V`, with value `j` say, and `V` lies in
the copy `j`. The restriction of the replicated sheaf to `V` is then the
transport of the restriction of `cmHarrisLocalSystem` to the induced open `W` of
`Sh_U(ℂ)` (`replicatedSheafSubopenRestrictionIso`), and `W` is homeomorphic to
`V`. Integral evaluation at a lift is bijective on `W`
(`cmHarrisIntegralBettiEvaluation_bijective`), hence so is rational evaluation
(`cmHarrisRationalBettiEvaluationEquiv`). By
`cmHarrisBettiSheafRestrictionConstantIso` the local system is constant on `W`.
Cohomology is invariant under the homeomorphism
(`SheafCohomologyHomeomorph.ordinaryCohomologyIso`), and `vanishing` applies on
`W`.

The Harris lattice has a basis (`harrisLatticeBasis`), and the transported
lattice is its image under a linear equivalence (`cmHarrisBettiLatticeFrame`).
The sections of the integral coefficient sheaf over an open `O` are the product,
over the finite index set `I`, of the integral Betti section modules on the
induced opens (`cmHarrisTopologicalIntegralSectionsIso`). Each factor is zero
when the preimage of the induced open in `X × G(𝔸_f)` is empty. Otherwise `O` is
nonempty, hence contractible, and evaluation at a lift identifies the factor with
a transported lattice.

## Source

M. Harris and R. Taylor, *The geometry and cohomology of some simple Shimura varieties*,
2001, §III.2, printed pp. 94–96, construct for each `i` the `i`-th torsion coefficient
sheaf of a level from the reduction `Λ/ℓ^iΛ` of a lattice `Λ` stable under the level and a
finite étale cover at a smaller level through whose deck group the action on that reduction
factors; the integral coefficient sheaf is the limit of these sheaves;
R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §1, printed p. 655, attaches to the representation
the rational Betti local system, modelled in the Library by `cmHarrisLocalSystem`. The
acyclicity and finiteness results of this module are derived and not stated in these
sources: they use that the open stars of a finite triangulation and their nonempty
intersections are contractible, on which the coefficient sheaves are constant.
