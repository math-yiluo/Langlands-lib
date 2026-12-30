# Normalizer representatives for two pointwise alcove fixers

`Chart.normalizer_cover` gives the existence step in the chart Bruhat
decomposition of `FacetHeckeFormula`, allowing different regular positions
$c_1,c_2$ for the two alcoves. The chart is normalized and realizes the
transport under the good prime and rank bounds. Assume a building datum
whose apartment axioms hold and whose reduced building has common
apartments. Assume also a single $d\in G(F)$ such that

- `Chart.HasTranslatedKPLattices` holds, meaning that at every position $v$,
  the rational chart lattices are the translates by $d$ of the Lie lattices
  at some apartment point $x_v$,
- conjugation by $d$ sends the normalizer of the building datum to
  elements normalizing a maximal split torus in the chart torus.

The predicate extends `Chart.KPLatticeAt` from a single position to the
whole transport, with a common $d$ and possibly different points $x_v$.
This uniformity allows comparison of the building facets at two positions
by cancelling the same translation. The proof derives the factorization
from the building quotient and the chart lattice comparison, assuming
the datum and $d$ are given.

## Comparing fixers

`Chart.KPLatticeAt.fixes_of_mem_compactStabilizer` uses the stabilizer
argument of `FacetKPAssembly` at the specified point $d\cdot x_v$.
Membership in the bounded stabilizer gives zero character heights.
Equivariance of the Moy–Prasad Lie lattices on the reduced building
shows that every rational chart lattice is preserved. The theorem
`FixesRational.fixesRational` then gives the geometric bounds required
by `Chart.Fixes`.

For $v$ in the alcove of $c$, `Chart.Coordinates.lattice_eq_of_sameAlcove`
gives equal rational lattices at every sufficiently small positive rational
depth. Testing on $\operatorname{Ad}(d)X$ cancels the common translation
(`Chart.KPLatticeAt.lieFiltrationReal_eq_of_lattice_eq`). The small
depth facet criterion in `KPLieLatticeFacetSeparation` thus puts $x_c$
and $x_v$ in the same affine facet. The sharp fixer of $x_c$ equals the
sharp fixer of this facet by `sharpFixer_eq_of_subset_facet`. It lies in
the bounded stabilizer of $x_v$ by `sharpFixer_le_compactStabilizer`.
Conjugating by $d$ and applying the preceding stabilizer argument for
every $v$ proves `Chart.KPLatticeAt.conj_mem_alcoveFixer`.

## Factoring a rational point

Apply `ApartmentQuotient.hasCommonTranslatedApartment_iff_factorization`
to $d^{-1}gd$ and the two points $x_{c_1},x_{c_2}$. This writes it as
$p n q$ with $n$ in the normalizer and $p,q$ in the respective sharp
fixers. Conjugating all three factors by $d$ gives the required product
for $g$. The proof uses only containment of the conjugated sharp fixers
in the full pointwise fixers. It makes no identification of a full point
stabilizer with the pointwise fixer of its alcove.
