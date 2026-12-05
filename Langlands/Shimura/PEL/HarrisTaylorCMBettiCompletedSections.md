# Scalar extensions of Betti sections to a completion of the coefficient field

`Langlands.Shimura.PEL.HarrisTaylorCMBettiCompletedSections` compares, over an open
`O` of `Sh_U(ℂ)`, two modules over the completion `K_λ` of the coefficient field
`K` at a place `λ` above `p`:
- the scalar extension, along the component map
  `HarrisCoefficientIntegers K p → K_λ`, of the integral Betti sections
  `cmHarrisIntegralBettiLocalSections`;
- the scalar extension, along `K → K_λ`, of the rational Betti sections
  `cmHarrisLocalSections`.

Both map to a common module of completed sections.

## Main declarations

- `cmHarrisCompletedBettiLocalSections D C ρ p U l O`: the `K_λ`-module of
  locally constant functions on the preimage of `O` in `X × G(𝔸_f)` with values in
  `K_λ ⊗_K W` and equivariant for the rational similitudes.
- `cmHarrisIntegralBettiToCompleted`: an integral section goes to its pointwise
  `λ`-component (`harrisCoefficientEquiv`).
  `cmHarrisRationalBettiToCompleted`: a rational section `t` goes to
  `x ↦ 1 ⊗ t x`.
- `cmHarrisIntegralBettiCompletedMap` and `cmHarrisRationalBettiCompletedMap`:
  their `K_λ`-linear extensions to the two scalar extensions.
- `cmHarrisCompletedBettiEvaluation_injective O x`: over a preconnected open,
  evaluation of completed sections at a point of the preimage is injective.
- `cmHarrisIntegralBettiCompletedMap_bijective` and
  `cmHarrisRationalBettiCompletedMap_bijective`: over a preconnected open, if
  integral (respectively rational) evaluation at a point is bijective, the
  corresponding completed map is bijective.
- `cmHarrisBettiLocalScalarIso l O hI hB`: for a preconnected open `O`
  (`[PreconnectedSpace O]`) on which integral evaluation (`hI`) and rational
  evaluation (`hB`) are bijective at every point of the preimage, the
  `K_λ`-linear equivalence between the two scalar extensions through the
  completed sections; `cmHarrisBettiLocalScalarIso_completed` states that it
  carries the integral completed map to the rational one.
- `cmHarrisCompletedBettiLocalSectionsRestrict`: restriction of completed
  sections to a smaller open.
- `cmHarrisBettiLocalScalarIso_restrict`: for opens `O' ≤ O`, both preconnected,
  with integral and rational evaluation bijective at every point of the preimage
  of `O` and at every point of the preimage of `O'`, the equivalence commutes
  with the scalar extensions of the restriction maps of integral and rational
  sections.

## Proof

Injectivity of completed evaluation follows as for rational sections: the
equality locus of two completed sections is locally constant and invariant
under the quotient relation, so it descends to `O`, and it is all of `O` when
`O` is preconnected and the locus is nonempty. For the integral map, the
composite of the completed map with evaluation at `x` is the scalar extension of
integral evaluation at `x`, followed by the identification of the scalar
extension of the transported lattice with `K_λ ⊗_K W`
(`cmHarrisBettiLatticeScalarExtension`). Both factors are linear equivalences,
so the composite is bijective, and injectivity of completed evaluation makes the
completed map bijective. The rational case is the same, with evaluation in the
rational frame. When the preimage of `O` is empty, all three modules are zero.
The equivalence `cmHarrisBettiLocalScalarIso` is the composite of one completed
map with the inverse of the other. Both completed maps are defined by pointwise values, so it
commutes with restriction.

## Sources

- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), §1, printed p. 655: a representation of `G` over a
  number field (absolutely irreducible there) gives a local system of vector spaces on the
  complex points of the Shimura variety. The Library models this local system by the rational
  Betti sections `cmHarrisLocalSections` of
  `Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology`, as `G(ℚ)`-equivariant locally constant
  functions on the preimage in `X × G(𝔸_f)`; the double quotient is that of Harris and Taylor,
  *The geometry and cohomology of some simple Shimura varieties*, §III.1, printed p. 92.
- Harris and Taylor, §III.2, printed pp. 94–96, construct lisse étale coefficient sheaves from
  a lattice stable under the level and apply the construction to the Harris level tower. The
  integral sections `cmHarrisIntegralBettiLocalSections` of
  `Langlands.Shimura.PEL.HarrisTaylorCMBettiLattice` take values in this lattice, transported
  to the Betti frame.

The results of this module are derived from these equivariant-function definitions; they are
not stated in the cited sources.
