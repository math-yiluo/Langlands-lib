# Length of the unitary Jacquet module of an induced square-integrable representation

Module `Langlands.Representation.Exponents.TemperedGeometricLengthBound`. This is derived
internal content: a length form of the step of Waldspurger's proof of Proposition V.1.1
that applies Lemma III.3.3 together with Lemma III.3.2.

Source: J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333 (`waldspurger-2003-plancherel`).
The relevant passages are:

- Lemma III.3.3 (printed p. 268): for a tempered admissible `π` of `M`, the unitary part
  `(I_P^G π)^w_{P'}` of the Jacquet module has a filtration whose graded pieces are
  `I^{M'}_{M'∩s·P}(s π^w_{M∩s⁻¹·P'})`, indexed by the double cosets `W^{M'} \ W^G / W^M`;
- Lemma III.3.2 (printed pp. 267–268): a tempered `π` with a central character is square
  integrable exactly when `V^w_P = 0` for every proper semi-standard parabolic `P`.

So for square-integrable `π` only the pieces with `M ∩ s⁻¹·P' = M` contribute. The Lean
proof takes both inputs from the Library's represented forms of these results:

- `temperedGeometricLemma`, from Renard, *Représentations des groupes réductifs p-adiques*,
  VII.2.5;
- `unitaryJacquetPart_eq_bot_of_tempered_squareIntegrable`, the forward direction of
  Renard VII.2.4;
- `squareIntegrableNormalizedTempered`, Renard VII.2.1, Remark 2.

## Results

`repLength_le_of_injective` (namespace `Langlands`). An injective intertwiner `ρ → σ` of
representations of a monoid over a field gives `repLength ρ ≤ repLength σ`. This is
`Module.length_le_of_injective` for the associated modules over the monoid algebra.

The following are in namespace `Langlands.Aubert.General.RepresentedParabolic`. Fix a
`GeometricLemmaIntersectionDatum` `D` at `z` for two actual rational parabolic triples
`P = MN` and `Q = LU`, a split component `a'` of its Levi `D.M'`, and a smooth
representation `σ` of `M(k)`.

- `GeometricLemmaIntersectionDatum.repLength_unitaryPieceRep_le`. The unitary piece
  `i^L_{Q'} e^* (r^M_{P'} σ)_0` (`D.unitaryPieceRep`) is no longer than the ordinary geometric
  piece `i^L_{Q'} e^* r^M_{P'} σ` (`D.pieceFunctor.obj σ`, the piece `Φ_Z` of Renard VI.5.1,
  printed pp. 161–162). The inclusion of the unitary part into
  the Jacquet module (`leviUnitaryJacquetModuleι`) is injective. Pulled back along `D.e`, it
  stays injective, and so does its normalized induction (`leviInductionMap_injective`).
- `GeometricLemmaIntersectionDatum.repLength_unitaryPieceRep_eq_zero`. If the unitary
  Jacquet part of `σ` along `D.p'` is `⊥`, the unitary piece has length zero. Its space is a
  space of functions with values in a subsingleton, so it is itself a subsingleton
  (`repLength_eq_zero_iff`).
- `repLength_leviUnitaryJacquetModule_le_sum_fullPieces`. Let `k` be a nonarchimedean local
  field with `T2Space k` and `G` connected reductive over `k`, with the canonical point
  topology and arbitrary local compactness and nonarchimedean group instances. Let `P = MN`
  and `Q = LU` be actual rational parabolic triples, `aL` a split component of `L`, `haarM`
  a Haar measure on `M(k)/Z(M(k))`, and `ρ` a smooth representation of `M(k)` that is square
  integrable modulo the centre (`IsSquareIntegrableModCenter`). Then there are:
  - an enumeration `c : Fin m ≃ P(k) \ G(k) / Q(k)` of the double cosets of the point
    images;
  - representatives `z i` of `c i`;
  - data `D i : GeometricLemmaIntersectionDatum … (z i)`,

  such that the unitary part `leviUnitaryJacquetModule q lQ rQ … haL (i_P^G ρ)` has length at
  most the sum of `repLength ((D i).pieceFunctor.obj ρ)` over the indices `i` for which
  `(D i).p'` is an isomorphism, that is, for which `P' = M ∩ z Q z⁻¹` is all of `M`.

## Proof of the main theorem

`ρ` is normalized-exponent tempered by `squareIntegrableNormalizedTempered`.
`temperedGeometricLemma` gives `m`, `c`, `z`, `D` and, for split components `a' i` of the
Levis `(D i).M'` (chosen by `splitComponentStatement`), a filtration `s` of the unitary
part with a permutation `e` of `Fin m` such that grade `j` is isomorphic to
`(D (e j)).unitaryPieceRep`. Its length is the sum of the lengths of the grades
(`repLength_eq_sum_of_filtration`). Reindexing by `e` (`Fintype.sum_equiv`) turns this into
the sum of the lengths of the unitary pieces over all `i`. That sum splits into the indices
with `(D i).p'` an isomorphism and the rest. For the rest, the unitary Jacquet part of `ρ`
along the proper parabolic `(D i).p'` vanishes by
`unitaryJacquetPart_eq_bot_of_tempered_squareIntegrable`, so these pieces have length zero.
For the full indices, each unitary piece is bounded by the geometric piece.
