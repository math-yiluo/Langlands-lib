# Transfer from `GL_{r+1}` to a central division algebra with two division places

`Langlands.Shimura.HarrisClozel.DivisionAlgebraSupercuspidalGlobalTransferStatement` is the
existence half of the simple global Jacquet–Langlands correspondence for a central division
algebra over a number field, for cuspidal representations with a supercuspidal component at a
division place. The module states it and does not prove it.

## Statement

Let `F` be a number field and `A` a finite-dimensional central `F`-algebra in which every nonzero
element is a unit, of dimension `(r + 1)²`. Let `v₀`, `v₁` be finite places with
`IsTwoPlaceDivisionDatum A r v₀ v₁`: they are distinct, `A` is division at both, split at every
other finite place, and split over the infinite adele ring. The adele quotient of `F` is compact
(`compactSpace_adeleQuotient`), which makes the cuspidal realizations of `GL_{r+1}` over `F`
available. Let `hCST` be the split-torus-character proposition and `hG` the connected
reductivity of the unit group scheme `G` of `A`, which specify the canonical right action on
`L²(A_G G(F) \ G(𝔸_F))`.

Let `S` be a cuspidal realization of `GL_{r+1}` over `F` with a spectral presentation `P`, a
unitary idele class character `χ` that is the central character of `S`, and a unitary form `b`
on `S` computing the determinant-band inner product. Assume `IsSupercuspidalTransferSource P v₀
v₁`: `S` is trivial on the positive split centre, every finite component of `P` is irreducible
and admissible, the component at `v₀` is supercuspidal and the component at `v₁` is
square-integrable.

Then there is a closed irreducible subrepresentation `T` of the canonical quotient `L²` of `G`
with `IsDivisionAlgebraGlobalTransfer A P v₀ v₁ χ hχ hSχ b hb hCST hG T`: at every finite place
an irreducible admissible representation of `G(F_p)` embeds in `T`; it is the local
Jacquet–Langlands partner of the component of `P` at `v₀` and at `v₁`, and is equivalent to the
component of `P` in a matrix chart at every other finite place; and the archimedean restrictions
of `T` and of the Hilbert completion of `S` have a common closed irreducible constituent.

## Which hypothesis is used where

- The splitting of `A` at the finite places other than `v₀`, `v₁` and at infinity is the
  hypothesis of the restricted-product comparison
  `DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`. It lets the tests on the two
  groups agree through matrix charts at those places, and it makes the relations
  `IsSplitLocalTransfer` and `IsInfiniteTransfer` meaningful.
- The supercuspidal component at `v₀` supplies the local factor at `v₀`: a truncated coefficient
  with vanishing constant terms, matched with a coefficient of its Jacquet–Langlands partner
  (`SupercuspidalCoefficientDivisionMatchingStatement`). It makes the image of the operator on
  `GL_{r+1}` cuspidal and selects the component at `v₀`.
- The place `v₁` carries test functions supported on regular elliptic elements, as the simple
  trace comparison `DivisionAlgebraCuspidalSimpleTraceComparisonStatement` requires. The square
  integrability at `v₁` makes the local Jacquet–Langlands partner there exist.
- Division of `A` at `v₀` and `v₁` gives the local division algebras of the local
  correspondence.

## Sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991), Théorème 3.3 (i), printed p. 108 (source
`clozel-1991-selfdual-galois`), after Vignéras and Arthur–Clozel: a cuspidal representation of
`GL(n)` that is square-integrable at the ramified places of the division algebra has an
automorphic partner on the division algebra, related by the local correspondence at every place.
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, 1984,
§B.1.a–c, printed pp. 78–79 (source `bdkv-1984-representations-local-field`), for the simple
trace formula argument with a supercuspidal place and a place of regular elliptic support.
Badulescu, *Global Jacquet–Langlands correspondence, multiplicity one and classification of
automorphic representations*, Invent. Math. 172 (2008), Theorem 5.1 (a), printed p. 413 (source
`badulescu-2008-global-jl`), for the correspondence for all discrete series, whose proof uses the
comparison of the discrete parts of the trace formulas.

`HarrisClozelSupercuspidalGlobalJLStatement` is the case of a CM field with a central simple
algebra with an involution of the second kind, division at a conjugate pair of places, with
supercuspidal components at both: there `v₀ = v`, `v₁ = conjPlace E v`, the splitting at
infinity holds because a CM field is totally complex, and the square integrability at `v` follows
from supercuspidality.
