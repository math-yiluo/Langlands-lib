# Torus comparisons from three pinned derived covers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
pp. 150–151, uses the torus of the simply connected cover of the
barred ambient group in comparing the two endoscopic tori. At the
lattice level `DiagramCoverTori` keeps the quotient `π` from the
original torus, the inclusion `ι` of the neutral fixed torus, the
derived covers of the first centralizer `m`, the barred endoscopic
group `h` and the barred ambient group `g`, and an identification
`ident` from the cocharacters of `h` to those of the ambient cover
`v`. This is the inverse of the barred identification going from the
ambient cover to the endoscopic torus.

`maps` uses `ι` after the upper covering map for `f`, the first
covering map for `e₁` and `ident` after the second covering map for
`e₂`. The three injections follow from the integral lattice results
for the covers and injectivity of `ι` and `ident`. The image of `f`
is fixed because `ι` takes values in the fixed lattice. `second_map`
cancels the identification to recover the second covering map.

Given a `DiagramRootTable` for these maps, `Evaluations` records its
barred root indices and the three root evaluations on `m`, `g` and `h`.
`Evaluations.ambient` uses the integral coroot images of the three
covers to complete the ambient diagram.

`Compatible` asks for each Galois element for a linear automorphism
of the original lattice and Weyl corrections to the pinned actions on
`m`, `g` and `h`. The actions must commute with the quotient, the fixed
inclusion and the composite of `ident` with the upper covering map.
`DiagramDerivedCover.liftStar` lifts a correction by
`DiagramLieCoverLattice.weyl_to_A` and uses pinned equivariance for
the star action itself. `Evaluations.lie` applies this on the first
and second covers. The two squares at `g` compose to give the
endoscopic identity in `DiagramTransport`. The covering maps also
give rational semisimplicity of both covering data, completing the
construction of `DiagramLieData`.
