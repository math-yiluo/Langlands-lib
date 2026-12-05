# Reductions and scalar extensions of the vertex-star cochains of a Harris level

`Langlands.Shimura.PEL.HarrisTaylorCMVertexStarCochains` uses the setting of
`Langlands.Shimura.PEL.HarrisTaylorCMFiniteCoverAcyclicity`. The space
`X_U(ℂ) ≅ I × Sh_U(ℂ)` is the space of complex points of a level of the Harris CM
tower; `T` is a finite triangulation of it; and the open stars of the vertices
of `T` form a finite open cover. Let `R = HarrisCoefficientIntegers K p` and let
`ℓ = harrisCoefficientPrime p`. The module compares two Čech complexes of this
cover: that of the integral coefficient sheaf
`cmHarrisTopologicalIntegralCoefficientSheaf` (the limit of the torsion
coefficient sheaves `cmHarrisComplexTopologicalCoefficientSystem`), and that of
the rational Betti local system `cmHarrisLocalSystem` repeated on the copies of
`Sh_U(ℂ)`. It proves the two cochain-level comparisons used in
`cmHarrisFiniteBettiCochainsOfOpenCover`:
- the torsion cochains are the reductions modulo `ℓ^i` of the integral cochains;
- after extension of scalars to a completion `K_λ` above `p`, the integral and
  rational cochains agree.

The results assume `[LocallyConnectedSpace C.Domain]` for the Harris domain
`C.Domain`.

The declarations take the parameters of the Harris coefficient systems on a level: the
unitary data `D`, the charts `C`, the statement hypotheses of the Weil-level tower
(`preservation` through `htor`), the representability `q`, the complex uniformization `u`,
the small level `U`, the representation `ρ` over a number field `K`, the finite place `p`,
and the hypotheses `existence`, `geometry` and `hRigid` (existence and geometry of
relative dual schemes and coarse rigidity at the level `U`).

## Main declarations

- `cmHarrisBettiLatticeReduce_reduction O hO j i`: on an open `O` of `X_U(ℂ)` that
  is contractible when nonempty, reduction from the integral Betti sections to
  the finite coefficient sections on the induced open of the copy `j`
  (`cmHarrisBettiLatticeReduce`, at stage `i`) satisfies three properties:
  - it is surjective;
  - it kills `ℓ^i`-multiples;
  - its kernel consists of `ℓ^i`-multiples.
- `cmHarrisIntegralCoefficientProjection_reduction O hO i`: on such an open, the
  limit projection from the integral coefficient sheaf to the `i`-th torsion
  coefficient sheaf has the same three properties on sections.
- `cmHarrisIntegralCochainReductionIso T hT`: the diagram of Čech complexes of
  the torsion coefficient sheaves on the vertex-star cover is isomorphic to the
  reduction tower `reductionTower ℓ` of the Čech complex of the integral
  coefficient sheaf.
- `cmHarrisCoefficientComponentOpen_preconnectedSpace O j`: if `O` is
  preconnected, so is the open it induces on each copy of `Sh_U(ℂ)`.
- `cmHarrisContractibleSectionsScalarIso l O hO`: on an open that is contractible
  when nonempty, a `K_λ`-linear equivalence between two scalar extensions:
  - the sections of the integral coefficient sheaf, extended along
    `harrisCoefficientComponentMap K p l`;
  - the sections of the replicated Betti sheaf, extended along `K → K_λ`.

  `cmHarrisContractibleSectionsScalarIso_restrict` shows that this equivalence
  commutes with restriction.
- `cmHarrisVertexStarScalarCochainIso T hT l`: the corresponding isomorphism of
  the two scalar-extended Čech complexes of the vertex-star cover.

## Proof

Fix an open `O` and a copy `j`. If no point of `X × G(𝔸_f)` lies over the induced
open, both section modules are zero. Otherwise `O` is nonempty, hence
contractible, and a lift `x` identifies both modules with lattice data:
- evaluation at `x` identifies the integral Betti sections with the transported
  lattice (`cmHarrisIntegralBettiEvaluation_bijective`), and hence, through
  `cmHarrisBettiLatticeFrame`, with the Harris lattice `Λ`;
- evaluation at the image of `x` identifies the finite coefficient sections with
  `Λ / ℓ^i Λ` (`cmHarrisBettiCoefficientEvaluation_bijective`).

Under these identifications the reduction is the quotient map
(`cmHarrisBettiLatticeReduce_apply`). The Library lemma
`moduleReductionProjection_properties` then gives the three properties. The
sections of the integral coefficient sheaf are the product over `I` of the
integral Betti sections (`cmHarrisTopologicalIntegralSectionsIso`), and the
sections of the torsion sheaves are the product of the finite coefficient
sections (`cmHarrisTopologicalCoefficientSectionProductIso`). Under these
products the limit projection is the product of the reductions
(`cmHarrisTopologicalIntegralSectionsIso_proj`), so the properties transfer
factorwise and along the commutative square. Every tuple intersection of vertex
stars is contractible when nonempty (`vertexStarIntersection_properties`). The
Library construction `finiteOpenCoverReductionTowerIso`
(`Langlands.Cohomology.SiteCech.FiniteOpenCoverReductions`) then builds the
reduction isomorphism from these properties of the limit cone.

For the scalar comparison, a nonempty contractible open is preconnected. The
induced opens are therefore preconnected, by the Library theorem
`preconnectedSpace_productComponentOpen`. Integral evaluation is bijective on
them, and therefore so is rational evaluation
(`cmHarrisRationalBettiEvaluationEquiv`). These are the hypotheses of
`cmHarrisTopologicalBettiSectionsScalarIso` and its restriction lemma. The
Library construction `finiteOpenCoverScalarCochainIso`
(`Langlands.Cohomology.SiteCech.FiniteOpenCoverScalars`) then assembles the
section isomorphisms on the tuple intersections, compatibly with the face
restrictions, into an isomorphism of complexes.

## Source

M. Harris and R. Taylor, *The geometry and cohomology of some simple Shimura varieties*,
2001, §III.2, printed pp. 94–96: for each `i`, the `i`-th torsion coefficient sheaf is
built from the reduction `Λ/ℓ^iΛ` of a lattice `Λ` stable under the level and a finite étale
cover at a smaller level through whose deck group the action on that reduction factors; the
`λ`-adic sheaf is the inverse system of these sheaves. R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §1, printed p. 655: the rational Betti local system
tensored with `K_λ` is the `λ`-adic sheaf. The cochain-level comparisons of this module are
derived from these definitions and are not stated in the sources.
