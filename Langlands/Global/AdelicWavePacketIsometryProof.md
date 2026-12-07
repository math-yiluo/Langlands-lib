# Proof of `WavePacketIsometryStatement`

Module `Langlands.Global.AdelicWavePacketIsometryProof`.

`Langlands.Global.wavePacketIsometry : WavePacketIsometryStatement`.

This is the wave packet isometry of Lapid 2011, Theorem 2, and Arthur 2005,
Theorem 7.2 (b), in the form of the statement
`Langlands.Global.WavePacketIsometryStatement` (module
`Langlands.Global.AdelicWavePacketIsometryStatement`): for a finite family
`(P i)` of parabolic subgroups with Weyl-compatible wave packet data, the
function `Φ = ∑ i, (n_P i)⁻¹ Θ i` is square integrable on `G(F) \ G(𝔸)` and

```
∫ ‖Φ(y.out)‖² dμG = ∑ i, (n_P i)⁻¹ ∫ Re (F i x, F i x)_{P i} d(spectralMeasure (n i))(x),
```

where `F i x = ∑ j, c i j x • v i j` and `n_P i = ∑ i', |T i i'|`.

## Proof

The proof is one application of

```
Langlands.Global.wavePacketIsometry_of_innerProduct
    (h2 : WavePacketInnerProductStatement)
    (hI : InducedInnerProductIntegrableStatement) :
    WavePacketIsometryStatement
```

from `Langlands.Global.AdelicWavePacketIsometryReduction` to

- `Langlands.Global.wavePacketInnerProduct_of_local localWavePacketInnerProduct :
  WavePacketInnerProductStatement`, which is Lapid's Proposition 2: wave
  packets are square integrable, and the inner product of two of them is
  given by formula (4). Here `Langlands.Global.localWavePacketInnerProduct :
  LocalWavePacketInnerProductStatement` (module
  `Langlands.Global.AdelicLocalWavePacketProof`) is Proposition 2 for wave
  packets whose coefficients are smooth and compactly supported where the
  continued Eisenstein series and the expansion coefficients are holomorphic,
  and `Langlands.Global.wavePacketInnerProduct_of_local` (module
  `Langlands.Global.AdelicLocalWavePacketStatement`) passes to the packets of
  `WavePacketInnerProductStatement`, whose coefficients have holomorphic
  continuations on all of `i𝔞_P^*`, by taking the set of coordinates to be
  the union of the supports of the coefficients;
- `Langlands.Global.inducedInnerProductIntegrable :
  InducedInnerProductIntegrableStatement` (module
  `Langlands.Global.AdelicInducedInnerProductIntegrableProof`), the absolute
  convergence of the inner products `(·,·)_P` on `A^2_P`.

The reduction carries the argument, described in
`Langlands/Global/AdelicWavePacketIsometryReduction.md`:

1. It expands `‖Φ‖² = ∑_{i,i'} (n_P i)⁻¹ (n_P i')⁻¹ (Θ i, Θ i')`. Square
   integrability of each `Θ i` is part of Proposition 2.
2. Proposition 2 for the ordered pair `(i, i')` writes `(Θ i, Θ i')` as the
   integral over `x` of the sum over `t : T i i'` of the pairings of
   `M(w t, λ) F i (λ)` with `F i' (w t λ)`. By the Weyl compatibility
   hypothesis of the statement the summand is `(F i' (w t λ), F i' (w t λ))_{P i'}`,
   and the measure-preserving coordinate changes turn the integral into
   `|T i i'| · ∫ (F i' x', F i' x')_{P i'} dx'`. Sesquilinearity of
   `inducedInnerProduct` on the spans involved needs the integrability
   statement.
3. The counting identity `∑ i, (n_P i)⁻¹ |T i i'| = 1` of
   `Langlands.Global.AdelicWeylSetAssociation` gives the sum over `i`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series* (2011), registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`: §3, printed
  p.314, Proposition 2, the space `L` and Theorem 2. Lapid concludes Theorem 2
  from Proposition 2 without further argument.
- J. Arthur, *An introduction to the trace formula* (2005), registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`: Theorem 7.2 (b),
  printed p.35.
- J. Getz and H. Hahn, *An introduction to automorphic representations*
  (2024), registered as `getz-hahn-2024-automorphic-representations`: §10.5,
  (10.22)–(10.24).
