# Finiteness of the Hecke class on a central division algebra

The theorem `Langlands.Automorphic.DivisionHeckeClass.divisionAlgebraHeckeClassFiniteness`
proves `DivisionAlgebraHeckeClassFinitenessStatement`, the Library form of the corollary
of Deligne–Kazhdan–Vignéras, B.1.e (1984, printed pp. 80–81). For the unit group `G'`
of the central division algebra, it counts the indices of a given Hilbert sum
decomposition of the canonical automorphic `L²([G'])` that meet the prescribed spherical
Hecke conditions outside `Ω` and the archimedean condition. At every place in `Ω`, the
local algebra is assumed split or division. [Statement and source](DivisionAlgebraHeckeClassFinitenessStatement.md)

The Lean proof applies `divisionAlgebraHeckeClassFinitenessReduction` to four theorems.

- `Langlands.Global.divisionAlgebraUnitsCompactQuotient` supplies compactness of the
  canonical quotient `[G']`.
- `divisionHeckeClassCommonLevel` gives a single open subgroup of the finite adelic
  group that fixes a nonzero vector in each summand in the Hecke class.
- `Langlands.Global.RestrictionSplitCentre.compactQuotientFixedLevelFiniteness` gives
  finiteness for an orthogonal family on a compact canonical quotient when one open
  level and one irreducible archimedean representation are fixed.
- `cuspidalRealizationArchimedeanIsotypic` gives isometric equivariant equivalences
  between the irreducible archimedean subspaces of the cuspidal `L²` realization.

The reduction handles the empty class directly. Otherwise it chooses an irreducible
archimedean subspace from a member of the class and transports its action to `G'(E_∞)`
along the archimedean chart. Isotypy gives an isometric equivariant copy of this fixed
representation in every member, and the common-level theorem supplies the fixed
vectors. The orthogonality of the Hilbert sum lets the fixed-level theorem count the
indices with both properties. The desired set is a subset of that finite set.
[Reduction proof](DivisionAlgebraHeckeClassFinitenessReduction.md)
