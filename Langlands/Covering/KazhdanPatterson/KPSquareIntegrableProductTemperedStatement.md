# Products of square-integrable genuine representations are tempered

The module `Langlands.Covering.KazhdanPatterson.KPSquareIntegrableProductTemperedStatement`
states the proposition `KPSquareIntegrableProductTemperedStatement`: for the Kazhdan–Patterson
covers `G̃_s` of `GL_s(F)`, every product `(π̃_1 × ⋯ × π̃_k)_ω̃` of genuine irreducible
square-integrable representations is tempered modulo the centre. Irreducibility of the product
is not asserted. This file states the proposition and does not prove it.

## The data

The binders are those of `KPTemperedClassificationStatement`.

- `F` is a nonarchimedean local field of characteristic zero, `n` is positive, `F` contains a
  primitive `n`-th root of unity (`hζ`) and `n` is nonzero in `F` (`hn`).
- `H` is the Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse,
  `K s = steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` for coefficient maps `ψ s` that take the
  value `H⁻¹ x y` on every Steinberg defect, and `G s = (K s).pointwiseMul (determinantTwist H c)`
  is the factor set of the cover `G̃_s` of `GL_s(F)` with twist `c`. `D s` is local splitting
  data for the projection of `G s` and supplies the topology of `G̃_s`; `ε` is a faithful
  character of `μ_n(F)`. Genuine representations are the objects of
  `KPGenuineSmoothRep (G s) (D s).topology ε`.
- `SquareIntegrable s π` says that `π` is irreducible and, for every Haar measure `μ` on the
  quotient of `G̃_s` by its centre with its Borel σ-algebra,
  `π.obj.IsSquareIntegrableModuloCenter μ`: for some unitary central character, the absolute
  values of all matrix coefficients are square-integrable on that quotient (module
  `Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability`). This is the predicate
  `SquareIntegrable` of `KPTemperedClassificationStatement`.
- `B` is a block shape of `r` with at least one block (`hB`), `π i` is a genuine representation
  of `G̃_{B.size i}` for each block `i`, `ω` is a character of the centre of `G̃_r`, and `P` is a
  genuine representation of `G̃_r`.

## The assertion

If every `π i` is square-integrable and `IsKPInducedProduct hn hA K H c D ε B hB π ω P` holds,
that is, `P` is isomorphic to the normalized parabolic induction of a metaplectic tensor product
`(π_1 ⊗ ⋯ ⊗ π_k)_ω` (module `Langlands.Covering.KazhdanPatterson.KPInducedProduct`), then for
every Haar measure `μ` on the quotient of `G̃_r` by its centre,
`IsTemperedModCenter P.obj.representation μ`: `P` is admissible and, for some unitary central
character, the absolute values of its matrix coefficients lie in `L^{2+ε}` of the quotient for
every `ε > 0` (module `Langlands.Representation.Classification.Tempered`).

## Relation to the source

This is the temperedness step in Zou's proof of Proposition 3.17 ("Page 19 of 33", the sentence
after Lemma 3.18): "the parabolic induction of a square integrable representation is (not
necessarily irreducible) tempered", with a reference to Waldspurger, Lemma III.2.3. Zou remarks
that the cited arguments hold for a finite central extension of a `p`-adic reductive group
because they rest on the characterizations of square-integrable and tempered representations by
exponents, which Ban and Jantzen prove for such extensions (Theorems 3.4 and 3.5).

The square-integrable representation of the covered Levi subgroup is written here as the
metaplectic tensor product of square-integrable representations of the block covers, as in Zou's
part 1; Zou, Theorem 2.1, describes the genuine irreducible representations of the covered Levi
subgroup in this way.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  Proposition 3.17 and its proof, "Page 18 of 33" and "Page 19 of 33"; Theorem 2.1, §2.3.
- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
  Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333. Source
  `waldspurger-2003-plancherel`: Lemma III.2.3.
- D. Ban and C. Jantzen, *The Langlands quotient theorem for finite central extensions of p-adic
  groups*, Glasnik Mat. 48(68) (2013), 313–334, doi:10.3336/gm.48.2.07. Source `ban-jantzen-2013-central-extensions`: Theorems 3.4
  and 3.5.
