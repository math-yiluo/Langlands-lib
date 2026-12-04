# Rigidity for the supercuspidal division class

`Langlands.Shimura.HarrisClozel.DivisionAlgebraSupercuspidalRigidityStatement` is the strong
multiplicity one theorem, in the form of equality of subspaces, for the summands of the
canonical quotient `L²` of the units of a central division algebra with a supercuspidal
Jacquet–Langlands type at a division place. The module states it and does not prove it.

## Statement

Let `F`, `A`, `r`, `v₀`, `v₁`, `hCST`, `hG` be as in
`DivisionAlgebraSupercuspidalMultiplicityOneStatement`. Let `T`, `T'` be closed irreducible
subrepresentations of the canonical quotient `L²` of the unit group `G` of `A`, both with
`IsSupercuspidalDivisionSummand A r v₀`. Suppose that there is a finite set of finite places
outside which `T` and `T'` have a common finite constituent: an irreducible admissible
representation of `G(F_p)` that embeds equivariantly into both restrictions
(`IsFiniteConstituent`). Then `T = T'`.

The conclusion is equality of the subspaces, which combines strong multiplicity one (the two
summands are isomorphic) with multiplicity one
(`DivisionAlgebraSupercuspidalMultiplicityOneStatement`).

## Sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991), Théorème 3.3 (ii), printed p. 108 (source
`clozel-1991-selfdual-galois`): an automorphic representation of the division algebra that is
isomorphic to the partner at almost every place is isomorphic to it, and the partner has
multiplicity one. Flath, *A comparison of the automorphic representations of GL(3) and its
twisted forms*, Pacific J. Math. 97 (1981), Theorem 2 and Corollary 6.4, printed pp. 374 and
398 (source `flath-1981-gl3-twisted-forms`): uniqueness of the cuspidal partner by strong
multiplicity one for `GL(3)`. Badulescu, *Global Jacquet–Langlands correspondence, multiplicity
one and classification of automorphic representations*, Invent. Math. 172 (2008), Theorem 5.1
(b)–(c), printed p. 413 (source `badulescu-2008-global-jl`), for all discrete series.

The route through the present statements: transfer each summand to `GL_{r+1}`
(`DivisionAlgebraSupercuspidalInverseTransferStatement`), identify the two cuspidal partners by
strong multiplicity one for `GL_{r+1}` (`CuspidalStrongMultiplicityOneStatement`), and conclude
with the identity of all local components and multiplicity one.
