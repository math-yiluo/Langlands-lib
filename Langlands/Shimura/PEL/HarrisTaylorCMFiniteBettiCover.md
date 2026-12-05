# Finite Betti cochain models from a finite open cover

`Langlands.Shimura.PEL.HarrisTaylorCMFiniteBettiCover` builds the data
`CMHarrisFiniteBettiCochains` (module
`Langlands.Shimura.PEL.HarrisTaylorCMFiniteBettiComparison`) from the Čech
complexes of a finite open cover `V` of the space `X_U(ℂ)` of complex points of a
Harris level. It assumes `[LocallyConnectedSpace C.Domain]`.

The declarations take the parameters of the Harris coefficient systems on a level: the
unitary data `D`, the charts `C`, the statement hypotheses of the Weil-level tower
(`preservation` through `htor`), the representability `q`, the complex uniformization `u`,
the small level `U`, the representation `ρ` over a number field `K`, the finite place `p`,
and the hypotheses `existence`, `geometry` and `hRigid` (existence and geometry of
relative dual schemes and coarse rigidity at the level `U`).

## Main declarations

- `cmHarrisFiniteBettiCochainsOfOpenCover V hV finiteInt reductionIso torAcyclic
  bettiAcyclic scalarIso`: the finite cochain data with two complexes:
  - as `integral`, the Čech complex of the integral coefficient sheaf
    `cmHarrisTopologicalIntegralCoefficientSheaf`;
  - as `rational`, the Čech complex of the rational Betti local system
    `cmHarrisLocalSystem` repeated on the copies of `Sh_U(ℂ)`
    (`DiscreteProductModuleSheaf.replicatedSheaf`).

  The hypotheses:
  - `finiteInt`: the sections of the integral sheaf over every tuple intersection
    are finitely generated;
  - `reductionIso`: the Čech complexes of the torsion coefficient sheaves are the
    reductions modulo the powers of `ℓ` of the integral Čech complex;
  - `torAcyclic` and `bettiAcyclic`: the torsion sheaves and the replicated Betti
    sheaf are acyclic for all Čech term functors
    (`ComplexDerivedComparison.TermAcyclic`);
  - `scalarIso`: the two Čech complexes become isomorphic after extension of
    scalars to every `K_λ`.

## Proof

Finitely generated sections on the tuple intersections give finitely generated
Čech terms (`moduleFinite_finiteOpenCoverCochainTerm`). On acyclic coefficients
the Čech cohomology of the cover is ordinary sheaf cohomology, naturally in the
sheaf (`finiteOpenCoverCohomologyIso`). Applied to the torsion diagram through
`reductionIso`, this gives the reduction data, including the transition maps of
the diagram. Applied to the replicated Betti sheaf and followed by
`replicatedSheafCohomologyIso`, it writes the rational cohomology as the product
over the copies of the cohomology of `cmHarrisLocalSystem`. The scalar data is
`scalarIso`.

## Source

M. Harris and R. Taylor, *The geometry and cohomology of some simple Shimura varieties*,
2001, §III.1, printed p. 92, describe the complex points `X_U(ℂ)` of a level as the
disjoint union of `# ker¹(ℚ, G)` copies of the double quotient `G(ℚ) \ (G(𝔸^∞)/U × X)`;
this is the origin of the copies of `Sh_U(ℂ)` in the uniformization
`X_U(ℂ) ≅ I × Sh_U(ℂ)`. In §III.2, printed pp. 94–96, they construct for each `i` the `i`-th torsion coefficient sheaf of a level from
the reduction `Λ/ℓ^iΛ` of a lattice `Λ` stable under the level. R. E. Kottwitz, *On the
λ-adic representations associated to some simple Shimura varieties*, Invent. Math. 108
(1992), §1, printed p. 655, attaches to the representation a local system of vector spaces
on the complex points, modelled in the Library by `cmHarrisLocalSystem`. The construction
in this module is derived and not stated in these sources. It uses Leray's comparison of
Čech and sheaf cohomology in the form proved in the Library
(`finiteOpenCoverCohomologyIso`): for coefficients acyclic for every Čech term functor of
the cover, the Čech complex computes sheaf cohomology. In the open-set formulation, this
holds when the coefficient sheaf has no higher cohomology on every finite tuple
intersection of the cover.
