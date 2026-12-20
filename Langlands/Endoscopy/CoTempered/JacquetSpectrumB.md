# Case (b) of AGIKMS §7.5 over one Jacquet spectrum

Module `Langlands.Endoscopy.CoTempered.JacquetSpectrumB`. Source: Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504, §7.5 "The inductive case (b)" (pp. 131–132), with Lemma 7.1.2, Lemma 7.2.3
(p. 125), Lemma C.2.3, Theorem C.4.3 (p. 174) and Theorem C.4.4 (1) (p. 175).

## Purpose

The inputs `JacquetDataB X Y C` of the case (b) step (module `JacquetCaseB`) use an abstract
derivative system `S` with an extraction `prev`, together with Theorem C.4.3
(`S.Criterion`) and Theorem C.4.4 (1) (`S.OddRule prev`) for it. In §7.5 the two tempered
representations `π̂₀` and `π̂₀'` (Aubert duals of the inducing representations `π₀`, `π₀'`)
and the derivative `D^{(m-1)}_{ρ₁|·|^x}` relating them live in one setting: the tempered
representations of the groups of the given family, with their Jacquet modules. This module
takes that setting to be a Jacquet spectrum `Z : JacquetSpectrum W` (module
`JacquetSpectrum`) and reduces the two theorems of Appendix C to realized derivatives of `Z`.

## `JacquetSpectrumB Z X Y C`

For a Jacquet spectrum `Z`, star-case data `X` (larger) and `Y` (smaller) and a chain `C` of
Lemma 7.2.3 for `X`, the structure records:

- the parameter data of §7.5, verbatim as in `JacquetDataB`: the dimension `n'`, the
  A-parameter `ψ₀' = φ̂₀'`, the L-parameter `φ_{π₀'}`, the identification of `Y.D.factors` with
  `X.D.factors` with only `n`, `ψ₀` and `φ_{π₀}` replaced, the equalities `Y.dim = X.dim` and
  `Y.block = X.block`, and the four block decompositions `split`, `split'`, `splitP` and
  `splitL` (`Parameter.IsBlockSum`) of `φ_{ψ₀}`, `φ_{ψ₀'}`, the lowered blocks and `φ_{π₀}`
  (Corollary C.5.2: `φ_{π₀} = φ_{π₀'} ⊕ (ρ₁(|·|^x ⊕ |·|^{-x}) ⊠ S₁)^{⊕ m-1}`);
- labels `σ₀ = π̂₀` and `σ₀' = π̂₀'` of `Z` with blocks `Z.param σ₀ = X.φ₀` and
  `Z.param σ₀' = Y.φ₀`;
- the pairings of Lemma 7.1.2 in the form
  `X.p₀ c e = correction X.φ₀ c e · Z.gen σ₀ c e` on the blocks of `X.φ₀`, and likewise for
  `Y` and `σ₀'` (`correction` is the sign of Lemma 7.1.2, module `NeighborSign`);
- `residual : Z.prev C.ρ C.d σ₀ = some σ₀'`, the embedding
  `π₀ ↪ (ρ₁|·|^{-x})^{m-1} ⋊ π₀'` read on Aubert duals by Lemma C.2.3;
- `type`, `sign` (the data `JacquetSignB` of Lemma 7.1.3 for the derivative system of `Z`)
  and `residualValue`, as in `JacquetDataB`.

## `JacquetSpectrumB.toData`

Given `A : JacquetSpectrumB Z X Y C`, a packet realization `R : StarCaseRealization X T` of
the larger datum (module `StarRealization`), the two statements
`JacquetCriterionStatement` (Theorem C.4.3 for a Jacquet spectrum, module `JacquetSpectrum`)
and `JacquetOddRuleStatement` (Theorem C.4.4 (1) for a Jacquet spectrum, module
`JacquetOddRule`), and their hypotheses for `Z`:

- `hsq`: the generator values at blocks of length `0` or `1` square to `1`;
- `htop`: every block `(ρ, d)` with `d ≥ 2` of every label has a realized top derivative
  `Z.Top σ ρ d`;
- `hprev`: at every odd multiplicity `m` with vanishing top power there is a realized
  derivative of order `m - 1`, `Z.OddPrevious σ ρ d`,

the definition `toData` produces `JacquetDataB X Y C` with derivative system `Z.system` and
extraction `Z.prev`:

- the parameter fields, `σ₀`, `σ₀'`, their blocks, `residual`, `type`, `sign` and
  `residualValue` are those of `A`;
- `criterion` is `JacquetCriterionStatement` applied to `Z`, `hsq` and `htop`;
- `oddRule` is `JacquetOddRuleStatement` applied to `Z`, `htop` and `hprev`;
- `dim_pos : 0 < X.dim C.ρ` is `StarCaseRealization.dim_pos` at the block
  `(C.ρ, C.d) ∈ X.φ₀` given by the chain (`C.mem` at `l = d`): every block of `X.φ₀` comes
  from a block of the packet table, whose Weil dimension is positive;
- `pairing₀`, `pairing₀'`: `DerivativeSystem.cotValue σ c e` unfolds to
  `correction (Z.param σ) c e · Z.gen σ c e`, which is the recorded value after rewriting
  `Z.param σ₀ = X.φ₀` (respectively `Z.param σ₀' = Y.φ₀`).

Composing with `JacquetCaseBStatement` (and `Parameter.SumGammaStatement`), the data
`A.toData R hcrit hodd hsq htop hprev` gives, in case (b) (`C.CaseB`),
`Y.D.factors.n < X.D.factors.n` and `Y.D.Equation → X.D.Equation`.
