# Lapid's Lemma 10 for bounded wave packets

Module `Langlands.Global.BoundedWavePacketProof` proves
`Langlands.Global.BoundedWavePacketStatement` (module
`Langlands.Global.AdelicBoundedWavePacketStatement`) as the theorem
`Langlands.Global.boundedWavePacket`, with no hypotheses. The proposition is Lemma 10 of
Lapid 2011 (§8, p.329): for wave packets of Eisenstein series whose coefficients are
measurable, bounded and compactly supported, the inner product formula (4) and the norm
bound (19). It is the conjunction of `BoundedWavePacketInnerProductStatement` and
`BoundedWavePacketNormBoundStatement`; the Markdown page of the statement module gives the
exact data and normalizations.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in:
On Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9):
§2, p.312 (unitarity of `M(w, λ)` on `i𝔞_P^*`), §3, p.314 (the space `W_P`, the norm (3),
formula (4) and Proposition 2) and §8, p.329 (Lemma 10, the bound (19) and its proof).

## Proof

`boundedWavePacket` is one application of the reduction
`Langlands.Global.boundedWavePacket_of_local` (module
`Langlands.Global.BoundedWavePacketReduction`). That theorem follows Lapid's proof of
Lemma 10: approximate the coefficients by smooth ones supported in a compact neighbourhood on
which the Eisenstein series are regular, use the bound (19) for the differences to show that
the smooth wave packets form a Cauchy sequence in `L²`, identify the limit by dominated
convergence, and pass to the limit in formula (4). Its five premises are supplied by the
following theorems, none of which takes hypotheses:

- `LocalWavePacketInnerProductStatement` (Lapid's Proposition 2, formula (4) and square
  integrability for wave packets in `W_P` under local regularity):
  `localWavePacketInnerProduct` (module `Langlands.Global.AdelicLocalWavePacketProof`).
- `LocalWavePacketNormBoundStatement` (the bound (19) for wave packets in `W_P`): the term
  `localWavePacketNormBoundReduction localWavePacketInnerProduct
  intertwiningSquareIntegrableExpansion intertwiningImaginaryUnitarity inducedInnerProductGram`.
  The reduction `localWavePacketNormBoundReduction` (module
  `Langlands.Global.LocalWavePacketNormBoundReduction`) carries out Lapid's argument for (19):
  formula (4) with `φ' = φ`, unitarity of the intertwining operators on the imaginary axis,
  Cauchy–Schwarz from Gram positivity of `(·,·)_P`, and the invariance of the spectral measure
  under `Ω(P, P)`. Its four premises are formula (4) as above; the finite expansions of
  `M(w, λ)φ` in square-integrable forms, `intertwiningSquareIntegrableExpansion`; the
  unitarity on the imaginary axis, `intertwiningImaginaryUnitarity` (both in module
  `Langlands.Global.LocalWavePacketMainTermLimitProof`); and the Gram positivity of
  `(·,·)_P`, `inducedInnerProductGram` (module
  `Langlands.Global.AdelicInducedInnerProductGramProof`).
- `InducedInnerProductSesquilinearStatement` (sesquilinearity of `(·,·)_P` on finite families):
  `inducedInnerProductSesquilinear` (module
  `Langlands.Global.InducedInnerProductSesquilinearProof`).
- `LeviProjectionExistenceStatement` (existence of a Levi projection `π : P ⟶ M` with
  `l ≫ π = 𝟙 M`): `leviProjectionExistence` (module
  `Langlands.Global.BoundedWavePacketGeometricInputsProof`).
- `WavePacketIwasawaCompatibleMeasureExistenceStatement` (existence of a Haar measure on
  `M(𝔸)` compatible with the Iwasawa decomposition): `wavePacketIwasawaCompatibleMeasureExistence`
  (same module).
