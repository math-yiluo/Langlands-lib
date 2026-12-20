# Splitting rational toral Lie classes along the simply connected derived cover: proof

Module `Langlands.Endoscopy.Weighted.DiagramLieCoverProof` proves
`Langlands.Endoscopy.Weighted.DiagramLieCoverStatement` (module
`Langlands.Endoscopy.Weighted.DiagramLieCover`) as the theorem
`Langlands.Endoscopy.Weighted.diagramLieCover`. The mathematics is the decomposition used by
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3: the Lie algebra of a
connected reductive group in characteristic zero is the sum of the Lie algebra of the simply
connected cover of the derived group and the Lie algebra of the connected centre.

The proof assembles five modules:

- `Langlands.Endoscopy.Weighted.DiagramLieCoverTorus`: the first assertion, as
  `DiagramLieCoverTorus.central_iff`.
- `Langlands.Endoscopy.Weighted.DiagramLieCoverLie`: injectivity of the differential of
  the cover in characteristic zero (`DiagramLieCoverLie.targetMapLinear_injective`).
- `Langlands.Endoscopy.Weighted.DiagramLieCoverLattice`: bijectivity of the toral
  coordinates, regularity, Weyl orbits and Galois invariance, all on cocharacter lattices.
- `Langlands.Endoscopy.Weighted.DiagramLieCoverLift`: over an algebraically closed field,
  every geometric point of `G` is a central point times the image of a point of the cover
  (`Langlands.GroupScheme.IsSimplyConnectedDerivedCover.exists_central_mul_lift`).
- `Langlands.Endoscopy.Weighted.DiagramLieCoverClass`: the formula for the rational class
  (`DiagramLieCoverClass.class_eq`), given that decomposition of geometric points.

## Assembly

After introducing the data, the first conjunct is `central_iff`. For the second, fix the
cover data `A`, `a`, `f`, `e`, `j` with `hc : IsDiagramLieCover a d f e j` and the
semisimplicity hypothesis `hA`. `K` has characteristic zero because `F → K` is
injective, and is algebraically closed as an algebraic closure. The roots and coroots
conditions of `hc` are the hypotheses `hroots` and `hcoroots` of the lattice lemmas, and
`hA.1` says the roots of `A` span the rational characters.

1. Injectivity of `df`: `hc.cover` writes `f = p ≫ i` with
   `IsSimplyConnectedDerivedCover i p`; apply `DiagramLieCoverLie.targetMapLinear_injective`.
2. Bijectivity of `diagramLiePoint`: as a function of pairs it is
   `diagramToralPoint ∘ psi` (`DiagramLieCoverLattice.lie_eq`), and both factors are
   bijective (`toral_bijective`, `psi_bijective`).
3. For each `x`, `y`: regularity is `regular_lie`; equality of orbits is `orbit_lie`;
   Galois invariance is `fixedBy_lie` applied, for each `σ`, to the automorphisms given by
   the star actions, which `e` intertwines by `hc.star`.
4. The class formula is `DiagramLieCoverClass.class_eq`; its decomposition hypothesis is
   `exists_central_mul_lift` for the cover produced by `hc.cover`.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
