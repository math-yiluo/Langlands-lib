# Inputs for the finite Fourier vanishing-cycles comparison

`FourierFiniteVanishingCyclesReductionStatement` gives hypotheses for
`FourierFiniteVanishingCyclesStatement`, the concentration and comparison of
Laumon (1987), (2.3.2) and Proposition (2.3.2.1), printed pp. 159–160. All
statements use the same universe.

The first three hypotheses concern the comparison. Trait restriction identifies
the pullback of the Fourier transform with the derived direct image of the
strict kernel. The natural proper exchange supplies a morphism on vanishing
cycles that is natural in the kernel and compatible with the Galois actions.
The componentwise proper base-change isomorphisms make that morphism
invertible by the distinguished triangles, using the exchange of SGA 7 XIII
(2.1.7.1). Vanishing on the affine source open implies support at the point at
infinity. Restricting the special-fibre direct image to the stalk at that point
then gives the comparison of stalks.

The other two hypotheses concern concentration.

- `PerverseFiniteTraitVanishingDegreeStatement` states the local calculation
  for a bounded constructible complex on the affine line with perverse Weil
  realization. Restrict the complex to the henselian trait at a finite target
  point. The cohomology of its vanishing-cycle stalk on the identity chart
  vanishes in degrees other than `−1`. This is the vanishing used in the exact
  sequence of Laumon (2.3.2), where the closed stalk has degrees `−1` and `0`,
  the geometric generic stalk has degree `−1`, and the degree `−1`
  specialization is injective. For a nontrivial character, apply the
  calculation to the perverse transform and transfer it by the stalk
  comparison.
- `TrivialCharacterFiniteChartAcyclicityStatement` states that the shifted
  extended kernel for the trivial character has zero vanishing cycles on the
  entire geometric special fibre. The Artin–Schreier factor is constant,
  so the kernel comes from the source projective line by pullback. This is
  the product acyclicity argument from SGA 4½, *Th. finitude*,
  Corollaire 2.16, printed p. 243, also used in Laumon's proof on the
  affine source open. In this case the stalk comparison transfers vanishing
  to the transform.
