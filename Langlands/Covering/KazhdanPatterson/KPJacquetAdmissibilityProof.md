# Proof of admissibility of Jacquet modules on the locally split cover

`kpJacquetAdmissibility` proves `KPJacquetAdmissibilityStatement` with the
same universes: the field \(F\) lives in universe `u` and the carriers of
the representations in universe `v`. It applies to every nonarchimedean
local field \(F\), every central cocycle on \(\mathrm{GL}_r(F)\) with
coefficients in \(\mu_n(F)\), every supplied local splitting, every \(n\)
with \(n\cdot 1_F\ne 0\) and every block shape \(B\). Nothing is assumed
about the residue characteristic.

## Implemented proof

Write \(E\) for the cover with the topology of the local splitting,
\(T\) for `kpParabolicTriple σ D hn B`, \(U\) and \(M\) for its lifted
radical and covered Levi, and \(\bar U\) for the radical of
`kpOppositeParabolicTriple σ D hn B`, the image of the canonical lift of
the opposite block radical.

1. `kpCover_hasOppositeIwahoriContractionBasis σ D hn B` supplies an
   element \(g\) of \(E\), central in \(M\), and the property
   `Jacquet.HasOppositeIwahoriContractionBasis U M Ubar g`: every open
   identity neighbourhood of \(E\) contains a compact open subgroup
   \(K\) with `Jacquet.IsIwahoriContraction K U M Ubar g`. This means
   that \(g\in M\), that \(K=(K\cap\bar U)(K\cap M)(K\cap U)\), that
   conjugation by \(g\) maps \(K\cap U\) into itself and carries each
   element of \(U\) into \(K\) after finitely many steps, and that
   conjugation by \(g^{-1}\) maps \(K\cap M\) and \(K\cap\bar U\) into
   themselves, its powers contracting \(K\cap\bar U\) uniformly into
   every open subgroup. The same \(K\) also satisfies
   `Jacquet.IsIwahoriContraction K Ubar M U g⁻¹`; the proof uses only
   the first property.
2. `Jacquet.HasOppositeIwahoriContractionBasis.hasIwahoriContractionBasis`
   turns this into `Jacquet.HasIwahoriContractionBasis U M Ubar`. An open
   subgroup of \(M\) in the induced topology is the trace of an open
   identity neighbourhood of \(E\), and a compact open subgroup inside
   that neighbourhood has its Levi part inside the given subgroup.
3. `Aubert.General.isAdmissible_normalizedJacquetFunctor_obj_of_iwahoriContraction`,
   applied to \(U\), \(M\), \(\bar U\), the closedness `T.closed_U` and
   the normalization `T.normalizes`, gives admissibility of
   `(Aubert.General.normalizedJacquetFunctor U M _ _).obj A` for every
   admissible smooth complex representation \(A\) of \(E\). That theorem
   removes the twist by the inverse half modulus, whose kernel is open,
   and applies Jacquet's lemma for compact open subgroups with Iwahori
   factorization and a contracting element of the Levi.

The functor of the statement,
`(trivialRadicalCharacter T).normalizedLocalizationFunctor`, is by
definition the smooth localization functor by \(U\) for the trivial
character \(1\) of \(U\), followed by the twist by
`T.inverseHalfModulus`, which is
`HaarModulus.closedInverseHalfCharacter U T.closed_U M T.normalizes`.
This is the definition of `Aubert.General.normalizedJacquetFunctor U M
T.closed_U T.normalizes`, so the two objects agree definitionally and the
conclusion of step 3 closes the goal without a transport.

The topology of \(E\) and the instances of local compactness and of a
nonarchimedean group on \(E\) and on \(\mathrm{GL}_r(F)\) are those fixed
in the statement: `D.topology`, `D.locallyCompactSpace`,
`D.nonarchimedeanGroup`, and the local field topology on
\(\mathrm{GL}_r(F)\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §I.2, p. 61 (PDF p. 28), the paragraph before
Proposition I.2.1, which cites Jacquet's theorem for linear groups.
The Lean proof follows the same argument: the Iwahori factorization
and contraction used for \(\mathrm{GL}_r(F)\) are lifted to the cover
through the local splitting.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
