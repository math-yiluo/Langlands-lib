# The Harris packet and the packet of the distinguished factor

In Kottwitz, *On the \(\lambda\)-adic representations associated to some simple Shimura
varieties*, Section 1, the real points of the multiplier-one group are a product of unitary
groups \(U(n(i), n(i'))\) for general signatures (p. 655), and the archimedean packet is cut
out by the central and infinitesimal characters of the contragredient of the coefficient
representation (p. 657). The signatures here are those of Harris and Taylor, *The Geometry
and Cohomology of Some Simple Shimura Varieties*, §I.7, Lemma I.7.1(2), pp. 52–53, carried by
the signature charts `C`: \((n-1,1)\) at the distinguished real place and definite at every
other real place. For these signatures this module proves that the packet classes are in
bijection with the packet classes of the factor of signature \((n-1,1)\), by composing four
results of the Library.

Notation: \(G_1\) is the norm-one slice `normOne σ` of the real points of \(G\), with
`σ = D.rationalInvolution`; \(d\) is the distinguished place `C.distinguished`;
`HarrisUnitaryGroup n Unit ()` is the matrix model of \(U(n-1,1)\); `coeff` is
`(coefficientDualLie D ρ).comp (normOneLieInclusion D C)`, the negative-transpose action of the
complexified Lie algebra on the dual of the coefficient space, restricted to the norm-one Lie
algebra; `χₘ hr χ⁻¹` is `harrisNormOneMatrixCentralCharacter D C hr χ⁻¹`, the inverse central
character restricted to the centre of the signature unitary group through the norm-one chart.

## Statement

`HarrisDistinguishedPacketComparisonStatement D C ρ`: for the rank hypothesis
`hr : 3 ≤ n ∨ ∃ i, i ≠ d`, a Haar measure \(\mu\) on \(G_1\), a Haar measure \(\mu_1\) on
`HarrisUnitaryGroup n Unit ()` and a character \(\chi\) of the centre of the real points, if
the coefficient representation is irreducible (`IsIrreducibleCoefficient D ρ`) and has central
character \(\chi\), then there is an equivalence

```
HarrisPacketClasses D C ρ μ χ ≃
  HarrisMatrixPacketClasses n Unit () μ₁
    ((χₘ hr χ⁻¹).comp (harrisMatrixDistinguishedCenterInclusion n d))
    ((coeff).comp (harrisFactorLieInclusion n d))
```

between the classes of the Harris packet and the classes of the one-place matrix packet at the
central character and Lie action restricted to the distinguished factor. The theorem
`harrisDistinguishedPacketComparison` proves it.

## Proof

The coefficient space is finite-dimensional by `harrisIrreducibleCoefficientFinite`, and its
dual is nonzero by `nontrivial_coefficientDual_of_isIrreducibleCoefficient`. The equivalence is
the composite of

1. `harrisNormOnePacketComparison`: the Harris packet classes and the norm-one packet classes;
2. `harrisNormOneMatrixPacketComparison`: the norm-one packet classes and the matrix packet
   classes of `HarrisUnitaryGroup n I d` at the pushed-forward measure
   `harrisNormOneMatrixMeasure D C hr μ`, the central character `χₘ hr χ⁻¹` and the Lie action
   `coeff`;
3. `harrisMatrixPacketDistinguishedBijection_statement`: the matrix packet classes and the
   one-place packet classes, for Haar measures on the signature unitary group (here
   `harrisNormOneMatrixMeasure_isHaar`), on `HarrisUnitaryGroup n Unit ()` (here \(\mu_1\)) and
   on the compact complement (here `Measure.haar`, the complement being compact by
   `compactSpace_harrisMatrixCompactComplement`), given an eligible compact-complement type;
4. `harrisCoefficientEligibleType`, which supplies that eligible type from the dual
   coefficient representation.

## Sources

- R. E. Kottwitz, *On the \(\lambda\)-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), Section 1, pp. 655–657: the real points of the
  multiplier-one group as \(\prod_j U(n(i), n(i'))\) for general signatures (p. 655), and the
  packet defined by the central and infinitesimal characters of the contragredient of the
  coefficient representation (p. 657).
- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies 151 (2001), §I.7, Lemma I.7.1(2), pp. 52–53: the signatures,
  \((n-1,1)\) at one real place and definite at the others (with the sign of the Hermitian
  form reversed).

The bijection with the packet of the factor of signature \((n-1,1)\) is derived in this
module from the comparisons above.
