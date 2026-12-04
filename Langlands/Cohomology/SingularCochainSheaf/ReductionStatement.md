# Reduction of the acyclicity of constant sheaves on contractible spaces

`ContractibleConstantSheafAcyclicityReductionStatement` is the implication

`ContractibleSingularCochainStatement → SingularCochainSheafResolutionStatement →
SingularCochainSheafAcyclicStatement → SingularCochainGlobalSectionsStatement →
ContractibleConstantSheafAcyclicityStatement`

at one universe `u`. Its conclusion is the statement of `Langlands.Cohomology.ContractibleConstantSheaf`:
on a contractible, strongly locally contractible paracompact Hausdorff space `X`, the constant sheaf
of an `R`-module `M` has vanishing ordinary cohomology in every positive degree. Its four
hypotheses concern the singular cochains of `Langlands.Cohomology.SingularCochainSheaf.Basic`:

- `ContractibleSingularCochainStatement`: on a contractible space the singular cochains with
  coefficients in `M` form a resolution of `M`;
- `SingularCochainSheafResolutionStatement`: on a strongly locally contractible space the
  sheafified singular cochains form a resolution of the constant sheaf of `M`;
- `SingularCochainSheafAcyclicStatement`: on a paracompact Hausdorff space every sheafified
  singular cochain sheaf has vanishing positive ordinary cohomology;
- `SingularCochainGlobalSectionsStatement`: on a paracompact Hausdorff space the singular cochains
  of the space map quasi-isomorphically to the global sections of the sheafified ones.

The implication is the outline of Petersen, *A remark on singular cohomology and sheaf
cohomology* (arXiv:2102.06927v3), §1.4 (PDF p. 1), followed by the vanishing of the singular
cohomology of a contractible space. By the resolution and acyclicity hypotheses,
`sheafComplex R M X` is an acyclic resolution of the constant sheaf. So its complex of global
sections computes the ordinary cohomology of the constant sheaf: this uses the Library's
`AcyclicResolutionComparisonStatement`, proved as `acyclicResolutionComparisonStatement`. By the
global-sections hypothesis, that complex is quasi-isomorphic to the singular cochains of `X`,
whose positive cohomology vanishes because `X` is contractible.
