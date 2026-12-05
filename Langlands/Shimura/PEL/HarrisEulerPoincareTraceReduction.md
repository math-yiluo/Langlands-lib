# Kottwitz's Lemma 3.2 for the Harris similitude group from four inputs

`harrisEulerPoincareTraceReduction` proves
`HarrisEulerPoincareTraceReductionStatement`: for a finite-dimensional
coefficient `ρ`, the conjunction `HarrisEulerPoincareTraceInputsStatement` of the
four propositions of `Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`
implies the summed form of Kottwitz's Lemma 3.2,
`HarrisEulerPoincareTraceStatement` of
`Langlands.Shimura.PEL.HarrisKottwitzRealInputs`. The four inputs are the
Euler–Poincaré function of Clozel and Delorme with fixed central character, the
determination of traces by tempered traces, the cohomology of the members of the
discrete-series packet and its vanishing on the other tempered representations.
The Markdown page of the inputs module describes them and their sources.

## Auxiliary results

- `TestFunction.linearCombination c f` is the finite linear combination
  \(\sum_i c_i f_i\) of test functions in `TestFunction σ χ`, and
  `TestFunction.linearCombination_apply` evaluates it. Smoothness
  (`IsSmoothReal.add`, `IsSmoothReal.const_smul`) and compact support on
  `normOne` are proved by induction over finite subsets of the index set.
  Covariance under the positive scalars follows by distributing the character
  factor over the sum and commuting it past each coefficient.
- `isCentrallyCovariant_linearCombination`: a linear combination of centrally
  covariant test functions is centrally covariant.
- `RealRepresentation.hasTrace_linearCombination`: if \(\pi(f_i)\) has trace
  \(z_i\) for each \(i\), then \(\pi(\sum_i c_if_i)\) has trace \(\sum_i c_iz_i\).
  The integrated operator is \(\sum_i c_iT_i\), trace class with
  \(\operatorname{tr}\sum_ic_iT_i=\sum_ic_i\operatorname{tr}T_i\)
  (`isTraceClass_add`, `isTraceClass_smul`, `operatorTrace_add`,
  `operatorTrace_smul` of `Langlands.Analysis.OperatorTraceProof`), and the
  Bochner integral of the combination is the combination of the integrals.
- `RealRepresentation.IsEquivalent.eulerPoincare_eq`: equivalent Hilbert
  realizations have the same Euler–Poincaré characteristic. A bounded
  intertwining equivalence restricts to a linear equivalence of the
  \(K_\infty\)-finite vectors that intertwines the \(K_\infty\)-actions and, by
  uniqueness of derivatives along one-parameter subgroups, the differentiated
  \(\mathfrak g_{\mathbb C}\)-actions. Tensoring with the identity of the
  coefficient space gives mutually inverse intertwiners of the coefficient
  modules, and `HarishChandraPair.cohomologyMap` with `cohomologyMap_comp` and
  `cohomologyMap_id` of `Langlands.Representation.Archimedean.RelativeCohomologyMaps`
  turns them into linear equivalences of every relative cohomology group. The
  restriction to finite vectors repeats the private construction of
  `Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence`.
- `eulerPoincare_eq_of_finrank`: if the cohomology has dimension \(N\) in degree
  \(n-1\) and vanishes in the other degrees, the Euler–Poincaré characteristic is
  \((-1)^{n-1}N\); the degree \(n-1\) lies in the summation range
  \(0,\dots,2(n-1)\).
- `eulerPoincare_eq_zero_of_subsingleton`: the Euler–Poincaré characteristic
  vanishes when all cohomology groups are zero.

## Proof

Fix an irreducible coefficient \(\xi\) with central character \(\chi\), a Haar
measure \(\mu\) on \(G_1\), a pairwise inequivalent family of packet members
\(\pi_1,\dots,\pi_m\) exhausting the packet, and centrally covariant
\(f_1,\dots,f_m\) with the signed pseudo-coefficient traces. Write \(c\) for
`componentCount σ`, which is positive by `harrisKottwitzComponents`, and
\(\operatorname{ep}(\pi)\) for `eulerPoincare D C ρ π`. The Euler–Poincaré input
gives a centrally covariant \(f_{EP}\) with trace \(\operatorname{ep}(\pi)\) on
every \(\pi\) with central character \(\chi^{-1}\). Let
\[
 H=\sum_{i=1}^m f_i-c^{-1}f_{EP},
\]
a linear combination indexed by `Option (Fin m)`. It is centrally covariant, and
whenever \(\pi(f_i)\) has trace \(z_i\) for every \(i\), \(\pi(H)\) has trace
\(\sum_iz_i-\operatorname{ep}(\pi)/c\).

Let \(\pi\) be tempered with central character \(\chi^{-1}\). The tempered part of
the signed pseudo-coefficient traces gives \(z_i=(-1)^{n-1}\) if \(\pi\) is
equivalent to \(\pi_i\) and \(z_i=0\) otherwise.

- If \(\pi\) is equivalent to some \(\pi_i\), this index is unique because the
  family is pairwise inequivalent, so \(\sum_jz_j=(-1)^{n-1}\). The
  Euler–Poincaré characteristic is invariant under equivalence, and the packet
  cohomology input with `eulerPoincare_eq_of_finrank` gives
  \(\operatorname{ep}(\pi)=\operatorname{ep}(\pi_i)=(-1)^{n-1}c\). The trace of
  \(\pi(H)\) is \((-1)^{n-1}-(-1)^{n-1}c/c=0\).
- Otherwise \(\pi\) is not a packet member, because the family exhausts the
  packet, so \(\sum_jz_j=0\) and the vanishing input gives
  \(\operatorname{ep}(\pi)=0\). The trace of \(\pi(H)\) is \(0\).

So \(H\) has trace \(0\) on every tempered representation with central character
\(\chi^{-1}\). Now let \(\pi\) be any representation with central character
\(\chi^{-1}\). The second part of the signed pseudo-coefficient traces gives a
trace \(z_i\) of every \(\pi(f_i)\): \(0\) if \(\pi\) does not have the
infinitesimal character of \(\xi^\vee\), and an integer otherwise. Then
\(\pi(H)\) has trace \(\sum_iz_i-\operatorname{ep}(\pi)/c\), and the tempered
trace determination input applied to \(H\) shows that this value is \(0\). Hence
\[
 \sum_{i=1}^m z_i=\frac{\operatorname{ep}(\pi)}{|\pi_0(G/Z(\mathbb R))|},
\]
which is the assertion of `HarrisEulerPoincareTraceStatement`.

## Source

The comparison of the averaged pseudo-coefficient with the Euler–Poincaré
function follows R. Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), printed p. 659 (PDF p. 7),
Lemma 3.2 and the remarks after it, which refer to the proof of Theorem 1.2 of
L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes
réductifs réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), printed p. 385,
and to Theorem I.5.3 of A. Borel and N. Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, 2nd ed., AMS 2000, printed
p. 17. [Original article](https://doi.org/10.1007/BF02100620)
