# Tempered genuine representations are summands of square-integrable inductions

The module `Langlands.Covering.KazhdanPatterson.KPTemperedSquareIntegrableSummandStatement`
states the proposition `KPTemperedSquareIntegrableSummandStatement`: for the Kazhdan–Patterson
covers `G̃_s` of `GL_s(F)`, every genuine irreducible tempered representation of `G̃_r`, `r > 0`,
is a direct summand of the normalized parabolic induction of a metaplectic tensor product of
genuine irreducible square-integrable representations of block covers. This is the existence
part of Lemma 3.19 of Zou, *Local metaplectic correspondence and applications*. This file states
the proposition and does not prove it.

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
- `SquareIntegrable s π` and `Tempered s P` are the predicates of
  `KPTemperedClassificationStatement`: `π` is irreducible and square-integrable modulo the
  centre (`IsSquareIntegrableModuloCenter`) for every Haar measure on the quotient of `G̃_s` by
  its centre, and `P` is irreducible and tempered modulo the centre (`IsTemperedModCenter`) for
  every such Haar measure.

## The assertion

Let `r > 0` and let `P` be a genuine representation of `G̃_r` with `Tempered r P`. Then there are

- a block shape `B` of `r` with at least one block (`hB`),
- genuine representations `π i` of `G̃_{B.size i}`, each with `SquareIntegrable (B.size i) (π i)`,
- a character `ω` of the centre of `G̃_r`,
- map data `m` identifying the block cover of the Levi subgroup of shape `B`, built from the
  factor sets `K (B.size i)`, with the covered Levi subgroup inside `G̃_r`, and
- a genuine representation `τ` of the covered Levi subgroup with
  `IsGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m hA
  (fun i => D (B.size i)) hB π ω τ`, that is, `τ` is the metaplectic tensor product
  `(π_1 ⊗ ⋯ ⊗ π_k)_ω` (module `Langlands.Covering.KazhdanPatterson.KPInducedProduct`),

together with morphisms `ι : P ⟶ I` and `p : I ⟶ P` with `ι ≫ p = 𝟙 P`, where
`I = (kpNormalizedInduction (G r) (D r) hn ε B).obj τ` is the normalized parabolic induction
of `τ`. So `P` is a direct summand of `I`.

The data `(B, π, ω, m, τ)` are the data of `IsKPInducedProduct` except the isomorphism of the
induction with `P`, which is replaced by the split embedding of `P`.

## Relation to the source

Zou's Lemma 3.19 ("Page 19 of 33") cites Waldspurger, Proposition III.4.1: an irreducible
tempered representation is a direct summand of a parabolic induction of an irreducible
square-integrable representation of a Levi subgroup, and that pair is unique up to conjugacy.
Zou remarks that the argument holds for a finite central extension of a `p`-adic reductive group
because it rests on the characterizations of square-integrable and tempered representations by
exponents, which Ban and Jantzen prove for such extensions (Theorems 3.4 and 3.5). The statement
here keeps the existence and omits the uniqueness. It takes the Levi subgroup standard, of shape
`B`, and writes the square-integrable representation of the covered Levi subgroup as a
metaplectic tensor product of square-integrable representations of the block covers (Zou,
Theorem 2.1).

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`:
  Lemma 3.19, "Page 19 of 33"; Theorem 2.1, §2.3.
- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après
  Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333. Source
  `waldspurger-2003-plancherel`: Proposition III.4.1.
- D. Ban and C. Jantzen, *The Langlands quotient theorem for finite central extensions of p-adic
  groups*, Glasnik Mat. 48(68) (2013), 313–334, doi:10.3336/gm.48.2.07. Source
  `ban-jantzen-2013-central-extensions`: Theorems 3.4 and 3.5.
