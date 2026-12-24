# Ngô's theorem gives the full-Levi Laurent identity: proof

`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.ngoFullLeviReduction`
proves `NgoFullLeviReductionStatement` of [NgoRealization](NgoRealization.md):
`LaurentRealizationStatement` implies `NgoFullLeviStatement` of
[UnitTransferAllMeasures](UnitTransferAllMeasures.md). All three are in the
namespace `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures`.

## Proof

Assume the realization `h` and Ngô's theorem `hNgo`
(`Langlands.Ngo.NonstandardStatement` in universe zero). Fix the isogeny, the
common action, the full Levi pair `M`, the finite field `k` with
`GoodResidueCharacteristic ψ k` and the data of `LaurentPairedInput M k` of
[FullLeviTransferAllMeasures](FullLeviTransferAllMeasures.md): the quotient `π`,
the frame `e`, the diagrams `A₁`, `A₂`, the prime `p` and the three
conditions on it.

The realization gives unramified families `X` and `Y` with diagrams `A₁` and
`A₂`. These are the witnesses of `LaurentPairedInput`. It remains to prove
`PairedLocalIdentity M (X.withMeasures mx) (Y.withMeasures ny) p` for all
measure systems `mx` and `ny`. The four hypotheses of `PairedLocalIdentity`
(good characteristic, invariant frame and the two unramified conditions) are
not used. For integral regular parameters `b` and `c` with
`PairedAt M (X.withMeasures mx) (Y.withMeasures ny) b c`, the realization
gives a local pair `P`, Haar measures `dt` and `du` with
`CameralHaar P.ψ P.g P.J P.K dt du`, and a factor `d`. With these,
`(X.withMeasures mx).stable b = d * P.s.orbital dt` and
`(Y.withMeasures ny).stable c = d * P.t.orbital du`.

`FullLeviTransferProof.coefficient_eq_one` gives `ρ.coefficient M = 1` at the
full Levi pair, so the goal becomes
`d * P.s.orbital dt = d * P.t.orbital du`. Ngô's theorem at `P` is
`MatchedLieIntegrals P.ψ P.g P.h P.J P.K P.s P.t`. Applied to `dt`, `du` and
the `CameralHaar` relation, it gives `P.s.orbital dt = P.t.orbital du`, and
multiplying by `d` closes the goal. The other conclusions of the realization
(the cardinality of the finite field and the identification of the isogeny)
are not used.
