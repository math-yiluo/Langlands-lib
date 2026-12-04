# Compact connected components of the Harris CM level

`cmHarrisCompactComponents` proves `CMHarrisCompactComponentsStatement`
for the complex level `cmHarrisComplexPoints D C U`, where
`U : SmallCMLevel D` is a sufficiently small level. Suppose the central
simple algebra is a division algebra. Then the level is homeomorphic to
a finite disjoint sum of quotients of the contractible unitary domain by
discrete lattices. Each lattice has a compact left quotient of the
norm-one group. Because the level is sufficiently small, every rational
component group is torsion-free
(`cmHarrisRationalComponentGroup_torsionFree`), so each lattice is
torsion-free and the projection from the domain to each quotient is a
covering map.

The fields of the statement are filled as follows.

- The index set is `CMHarrisChartIndex`, with representatives
  `cmHarrisChartArchimedean` and `cmHarrisChartFiniteAdelic`, and the
  chart is the homeomorphism `cmHarrisComponentChart`, which equals
  `cmHarrisComponentProjection` on each summand
  (`cmHarrisComponentChart_apply`).
- Finiteness: the level is compact
  (`compactSpace_cmHarrisComplexPoints`), so the disjoint sum is
  compact. Its projection onto the index set with the discrete topology
  is continuous and surjective, so the index set is compact and discrete,
  hence finite.
- Contractibility of the domain is `contractibleSpace_harrisUnitaryDomain`.
- Discreteness is `discreteTopology_cmHarrisComponentLattice`, proved
  below.
- Compactness: each summand is a closed subset of the compact disjoint
  sum, hence compact. Since the subgroup `harrisUnitaryCompact` is
  compact, `compactSpace_leftQuotient_of_homogeneousOrbit` makes the left
  quotient of the norm-one group by the lattice compact.
- Covering: `isCoveringMap_homogeneousOrbitProjection` applies to the
  discrete, torsion-free lattice and the compact subgroup.

`discreteTopology_cmHarrisComponentLattice`: let \((t,g)\) be a chart
representative and \(j\) the unitary inclusion of the norm-one group
into the real similitude group. A lattice element \(z\) satisfies
\(t\,j(z)\,t^{-1} = \gamma_\infty\), where \(\gamma_\infty\) is the real
image of a rational similitude \(\gamma\) with multiplier one and
\(g^{-1}\gamma_f g\in K_f\), and \(\gamma_f\) is its finite-adelic image.
Let \(B\) be a compact set in the norm-one group and suppose \(z\in B\).
Then the pair \((\gamma_\infty,\gamma_f)\) lies in the image of all
rational similitudes under `harrisAdelicHomeomorph`. Call this the
principal rational image. The pair also lies in the compact product
\(tj(B)t^{-1}\times gK_fg^{-1}\). The principal rational image is
discrete (`AdelicGroupPoints.isDiscrete_rationalSubgroup` for the smooth
affine group scheme `D.rationalGroupScheme`), hence closed. Its
intersection with the compact product is therefore finite, and so is the
real projection of that intersection. This projection contains
\(t\,j(z)\,t^{-1}\) for every lattice element \(z\) in \(B\), and
\(z\mapsto t\,j(z)\,t^{-1}\) is injective, so the lattice meets \(B\) in
a finite set. Choose a compact neighbourhood \(B\) of the identity and
remove the finitely many nonidentity lattice points from its interior. The result is an open set that meets the
lattice only in the identity, so the lattice is discrete.

The module also contains two private lemmas. The first says that the real
component map of each rational component group is injective. The second
says that each lattice is torsion-free, as the injective image of the
torsion-free rational component group
(`cmHarrisRationalComponentGroup_torsionFree`). The module
`HarrisTaylorCMComponentLattices` proves both facts publicly as
`cmHarrisRealComponentMap_injective` and
`cmHarrisComponentLattice_torsionFree`. Those statements carry the
additional hypothesis `[IsScalarTower E F A]`, which says that the scalar
map \(E\to A\) factors through \(E\to F\to A\). The target statement does
not assume this hypothesis, so the private lemmas prove the two facts
without it. Injectivity comes from the matrix chart
`realSimilitudesEquiv` for a basis of \(A\) over \(E\)
(`Module.finBasis E A`) and injectivity of the diagonal real points.

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties*, §III.1, printed pp. 90–92
(`harris-taylor-2001-geometry-cohomology-simple-shimura`, SHA-256
`5be28164b61d6f6cc28dd9e6b990d669504f3470860b230ebbc97e3da10af56b`)
states the local smallness condition on levels (p. 90). It describes the
complex points of the moduli space as a disjoint union of copies of one
double quotient of the rational similitude group. The space
`cmHarrisComplexPoints` is that single double quotient. The covering
argument follows Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, 2nd ed.,
Chapter VII, §2.1, printed p. 139
(`borel-wallach-2000-continuous-cohomology-2nd-ed`, SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`).
