# Reduction of the middle-degree Galois representation of Clozel's transfer

> **Conditional reduction.** The earlier CM chart in this reduction requires a separate justification. Keep all premises explicit. For a trace at `vθ` on the normalized tower the right-frame test has index `θ.comp (starRingEnd ℂ)`. When matching a prescribed output place, also transport the Galois representation by CM conjugation. See [CM place and frame conventions](../../../../notes/harris/cm-frame-frobenius-conventions.md).

The theorem `harrisMiddleDegreeGaloisReduction` in
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame` proves
`HarrisMiddleDegreeGaloisReductionStatement.{wS, wR, uV}`. The five hypotheses give
the trace identity, regular vanishing, level comparisons, good primes and arithmetic
normalization.

The proof applies `exists_compatibleCoefficientCompletionEmbedding` to
`ιℓ.symm` and `j`. It obtains a coefficient place `λ` above `ℓ` and a continuous
map `f : K_λ →+* ℚ̄_ℓ` whose restriction to `K` is `ιℓ ∘ j`. The admissibility,
irreducibility and regularity from `IsClozelSimilitudeTransfer` allow
`cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity` to be applied to the trace
identity and vanishing hypotheses. This yields a signed integer `a` and a
finite exceptional set of rational primes. The level comparisons provide the
fixed-vector comparisons in every degree and continuity and finite
dimensionality in degree `r`. Occurrence in that degree makes the multiplicity
space nontrivial, hence `a ≠ 0`. Its continuous Galois representation is
`cmHarrisLambdaHeckeMultiplicityObjects` over `K_λ`.

The proof excludes the rational prime `ℓ` and the finite sets of rational
primes from Kottwitz's theorem, the transfer and the good-primes hypothesis.
Each prime has finitely many places of `F` of that residue characteristic,
so the excluded places form a finite set. For a remaining place `w`,
`range_harrisPrime` gives a complex embedding inducing `w` through a
chosen algebraic identification. The proof uses
`exists_padicAlgClComplexEquiv_extending` to retain the distinguished complex
embedding of the charts and choose `θ : ℂ →+* ℚ̄_p` inducing the same place.

At such a place outside the spectrum's exceptional set, the good-primes
hypothesis supplies a standard unramified chart and a local component of
`π_f`. The matching clause of the transfer supplies a right-frame polynomial
`P` for this chart and component, with roots through `j` given by the spectral
parameters scaled by `q_w^(r/2) μ_w(ϖ)`. Kottwitz's middle-degree chart clause
gives the Euler polynomial of the multiplicity representation as the reverse
of `P^|a|` mapped to `K_λ`. The arithmetic normalization hypothesis applied
to these polynomials and `f` supplies the associated representation of rank
`|a| (r + 1)` with positive multiplicity `|a|`.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations
  automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), pp. 97–145.
  The proof of Théorème 5.3 on printed pp. 141–142 uses the Frobenius
  comparison and untwists by the Hecke character. §5.3 and Théorème 5.7 on
  printed pp. 142–144 give the CM case.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108 (1992), pp. 653–665. Theorem 1
  on printed p. 657 gives the signed multiplicity, and the regular case
  on printed p. 658 concentrates the contribution in the middle degree.
