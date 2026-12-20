# The first derivative witness for a Jacquet spectrum

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
proof of Lemma 7.2.3 (p. 125), Definition C.2.1 and Theorem C.4.3.

## Role

The proof of Lemma 7.2.3 starts from a block `ρ ⊠ S_l`, `l ≥ 2`, of the tempered dual `σ` of
the inducing representation. When that block has multiplicity one, its first derivative
`D_{ρ|·|^x}(σ)` must be nonzero, where `l = 2x + 1`. The module
`Langlands.Endoscopy.CoTempered.FirstDerivative` derives this witness from a
`FirstWitnessRealization`. Its clause `deriv` says that, at multiplicity one, the derivative
recorded in the derivative system is nonzero exactly when `ρ₀|det|^x ⊗ τ` occurs in the
Jacquet module of the actual representation.

For the derivative system `X.system` of a `JacquetSpectrum` `X`, the derivative at the full
multiplicity `k` of `(ρ, d)` is extracted from the power `(jac ρ d)^k` applied to the label
of `σ`. At `k = 1` this power is the first Jacquet operator itself. So the clause `deriv`
follows from two inputs:

1. the packet calculation `JacquetSpectrum.Top` at the block (Theorem C.4.3 in the
   coordinates of `X`), whose consequence `Top.none_iff` says that the derivative is `none`
   exactly when the power vanishes;
2. `JacquetSpectrum.DetectsFirst`: the first Jacquet operator detects actual Jacquet
   occurrence, which is Definition C.2.1 of the first derivative read in the coordinates of
   `X`.

## Lean declarations

- `JacquetSpectrum.DetectsFirst X σ C T attached π`: for every block `(ρ, d)` of `σ` with
  `d ≥ 2`, `X.jac ρ d (single (X.code σ) 1) ≠ 0` if and only if
  `C.OccursTwist T π (attached ρ) ((d - 1) / 2)`.
- `JacquetSpectrum.system_deriv_ne_none_iff`: given `D : X.Top σ ρ d` and multiplicity one,
  `X.system.deriv ρ d σ ≠ none ↔ X.jac ρ d (single (X.code σ) 1) ≠ 0`. The proof rewrites
  with `Top.none_iff`, the definition of `JacquetSpectrum.power`, the multiplicity, and
  `pow_one`.
- `FirstWitnessRealization.ofSpectrum`: builds a `FirstWitnessRealization X E C Y.system σ`
  for a Jacquet spectrum `Y`. The clauses `T`, `rep`, `param`, `attached`, `twist`,
  `aubert`, `casselman`, `goodParity` and `support` are passed through. The clause `deriv` is
  obtained from `Top` at the blocks of multiplicity one together with `DetectsFirst`, by
  composing the two equivalences above.

Together with `firstDerivativeWitness`, this gives `FirstDerivativeWitness Y.system σ`
whenever the inducing representation is not almost supercuspidal.

## Scope

This module defines the detection condition and proves the reduction. It does not construct
a Jacquet spectrum from actual representations, and it proves neither `Top` nor
`DetectsFirst` for any spectrum.
