# The lower-rank truncation estimate at a standard Levi

Theorem 7.1 of P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426
(2023), 109107 (journal p. 25, estimate (ii) on journal p. 26) is proved by induction on the
semisimple rank. On journal p. 29 the theorem is applied, by the induction hypothesis, to the
Levi subgroups \(M_Q\) of the proper standard parabolic subgroups \(Q\), with the base point
\(T_{0,M_Q}=T_0-T_{0,Q}\) of journal p. 23, and, using the K-finiteness of the data, to finitely
many Eisenstein series and test forms on \(M_Q(\mathbb A)\).

This module makes both steps explicit for the Library's form of the induction.
`LowerInductionEstimateStatement` (proved by `lowerInductionEstimate`) instantiates the
lower-rank hypothesis `SiegelCompactTruncationEstimateFor` of the intrinsic standard family of
\(M_Q\) with the data inherited from \(G\). `lowerInductionEstimate_cutoff` specializes it to the
projected base point. `LowerInductionComparisonsStatement` (proved by `lowerInductionComparisons`)
turns the resulting conclusion of `TruncationEstimateAtStatement` for the intrinsic family into
one comparison at the central point with constants uniform over finitely many pairs of an
Eisenstein family and a test form. Both statements are derived bookkeeping steps; neither is
stated in the source. The module adds no analytic fact about Eisenstein series: the estimate
for the intrinsic family is a hypothesis.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`, with maximal split torus
`fam.T` and real torus space `V fam.T`. `Q` is a standard index of `fam` and `K` a subgroup of
`G(𝔸)`.

- `M = fam.M Q` is the standard Levi subgroup \(M_Q\). The module registers as local instances
  that it has affine structure morphism (from the connected reductivity of the Levi, a field of
  `fam`), is affine (`fam.affineM Q`) and is locally of finite type (`fam.finiteTypeM Q`).
- `low = fam.intrinsicStandardFamily Q` (module `Langlands.Global.AdelicIntrinsicStandardFamily`)
  is the standard parabolic family of \(M_Q\) given by the maximal split torus and the generic
  cocharacter of `fam` inside \(M_Q\); its torus is `fam.T` and its simple relative roots are the
  roots in `Q`.
- `KM` is the inverse image of `K` under the map \(M_Q(\mathbb A)\to G(\mathbb A)\) induced by
  the inclusion of \(M_Q\) in \(G\).
- `cutoff = fam.intrinsicLeviTruncationParameter Q` (module
  `Langlands.Global.AdelicIntrinsicLeviTruncationSector`) is the linear projection of `V fam.T`
  onto the coroot span of \(M_Q\) along the common kernel \(\mathfrak a_Q\) of the roots in `Q`;
  it maps \(T_0\) to \(T_{0,M_Q}=T_0-T_{0,Q}\), and every root \(\alpha\in Q\) has the same value
  at `cutoff T₀` as at `T₀` (`intrinsicLeviTruncationParameter_eval`).
- `IsSiegelCovering … C T₀` (module `Langlands.Global.ArthurSiegelSetsStatement`) says that for
  every standard parabolic \(P_1\) of the minimal family one has
  \(G(\mathbb A)=P_1(F)\,S^{P_1}(T_0,\omega)\) for the Siegel sets built from the compact sets of
  `C`; `IsRationalCovering C` is the rational covering (7.1) of Delorme (journal p. 22).
- `fam.SiegelCompactTruncationEstimateFor`, `fam.LowerSiegelCompactTruncationEstimates` (module
  `Langlands.Global.AdelicSiegelCompactTruncationInduction`) and
  `fam.TruncationEstimateAtStatement hK C T₀ vol` (module
  `Langlands.Global.AdelicCompactTruncationEstimateReduction`) are the per-compact truncation
  estimate with Siegel coverings, its lower-rank hypothesis for the intrinsic families of all
  proper standard Levis, and the conclusion of Theorem 7.1 for fixed compact `K`, compact factors
  `C`, base point `T₀` and weights `vol`.
- `IsTruncationHaarWeight hK vol` (module `Langlands.Global.AdelicTruncationHaarWeight`) says
  that for every standard index `Q`, `vol Q` is the positive scalar by which the relative coroot
  product measure of `Q` must be multiplied so that the Iwasawa coordinate map pushes it to the
  Haar measure of `G(𝔸)¹`; these are Delorme's Haar constants \(C_Q\).

## The lower estimate at a standard Levi

`LowerInductionEstimateStatement fam Q` says: let `K` have Iwasawa coverage
`hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is compact and \(P_0(\mathbb A)K=G(\mathbb A)\)),
let `C` be compact factors for the minimal standard parabolic and `T₀ ∈ V fam.T`. Assume

1. for every standard index `I`, the inverse image of `K` in `(fam.M I)(𝔸)` is a maximal compact
   subgroup of it;
2. `IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K`;
3. `C.compactSubgroup = K`;
4. `IsRationalCovering C`;
5. `IsSiegelCovering fam.connectedReductive fam.maximalSplit (fam.isIwasawaCompact_standardBot hK)
   fam.bijective_restrictToTorus_bot C T₀`;
6. `low.SiegelCompactTruncationEstimateFor` (the induction hypothesis for \(M_Q\)).

Then for every proof `hKL` that `KM` has Iwasawa coverage for the minimal parabolic of `low`
there are compact factors `CL` of `low` with `CL.compactSubgroup = KM` and `IsRationalCovering CL`
such that for every `T₁ ∈ V fam.T` with \(\alpha(T_1)\le\alpha(T_0)\) for every root
\(\alpha\in Q\), and every `volM` with `low.IsTruncationHaarWeight hKL volM`, the statement
`low.TruncationEstimateAtStatement hKL CL T₁ volM` holds.

`lowerInductionEstimate_cutoff` assumes `Q < fam.top`, the same data and conditions 1–5, and
`fam.LowerSiegelCompactTruncationEstimates` in place of condition 6. For every `hKL` it gives
`CL` as above with `low.TruncationEstimateAtStatement hKL CL (cutoff T₀) volM` for every coroot
Haar weight `volM` of `low`: this is Delorme's induction hypothesis on journal p. 29 at the base
point \(T_{0,M_Q}\).

### Proof

`intrinsicStandardCompact` (module `Langlands.Global.AdelicIntrinsicStandardFamily`) gives, from
`hK` and conditions 1 and 2, the positive-torus compatibility of `KM` for `low` and the maximality
of the inverse images of `KM` in the standard Levis of `low`. `intrinsicSiegelCovering` (module
`Langlands.Global.AdelicIntrinsicSiegelCovering`) gives, from `hK`, conditions 3–5, the
maximality of `KM` (condition 1 at `Q`) and `hKL`, compact factors `CL` with compact subgroup
`KM`, the rational covering, and the Siegel covering of \(M_Q(\mathbb A)\) at every `T₁` with
\(\alpha(T_1)\le\alpha(T_0)\) for \(\alpha\in Q\). Condition 6, applied to `KM`, `hKL`, `CL`,
`T₁` and `volM`, has all its premises: the maximality of `KM` and of its inverse images, the
positive-torus compatibility, `CL.compactSubgroup = KM`, the rational covering, the Siegel
covering at `T₁` and the Haar weight. For the cutoff version, `LowerSiegelCompactTruncationEstimates`
at `Q < fam.top` is condition 6, and `intrinsicLeviTruncationParameter_eval` gives
\(\alpha(\mathrm{cutoff}\,T_0)=\alpha(T_0)\) for \(\alpha\in Q\).

## Lower comparisons for finitely many pairs

`LowerInductionComparisonsStatement fam Q` concerns one application of the lower estimate. Fix
`hKL`, compact factors `CL` of `low`, `T₁ ∈ V fam.T` and weights `volM`, and assume
`low.TruncationEstimateAtStatement hKL CL T₁ volM`. Fix moreover

- a closed matrix embedding `rho : MatrixRepresentation M (Fin N)` (`IsClosedSubgroup rho`), with
  `hsmooth : SmoothOfRelativeDimension d (fam.M Q).X.hom` and the adelic differential calculus
  `hcalc`;
- finite types `Iu` and `Iv`;
- for each `l ∈ Iv` a function `Φ l` on \(M_Q(\mathbb A)\) with
  `IsLogSquareIntegrableAutomorphicForm F M KM rho hsmooth hcalc (Φ l)`;
- for each `j ∈ Iu` a standard index `P j` of `low`, a function `φ j` with
  `IsSquareIntegrableInducedForm` for `KM` and the parabolic `low.p (P j)`, a proof that
  `low.p (P j)` is a closed immersion, its Iwasawa coverage `hKP j` by `KM`, a root presentation
  `r j` with the monomorphism, finiteness of the relative Weyl group and splitness hypotheses
  `hA j`, `hT j`, and a function `E j` of the complex parameter \(\lambda\) of `low.P (P j)`,
  meromorphic in coordinates on a set `DE j` containing the imaginary parameters and equal to the
  Eisenstein series `(hKP j).eisensteinSeries (φ j) λ` for every \(\lambda\) that is regular above
  some threshold for `r j`;
- for each `j` real coordinates `e j` and complex coordinates `ec j` on the parameters with
  `ec j (i y) = imaginaryParameter (e j y)`, where `i y` is the point \((i\,y_k)_k\);
- real coordinates `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` and coordinates on the real character dual of
  the top parabolic of `low` (the lower estimate requires them; the conclusion, at the central
  point `1`, does not involve them).

These are, for each pair \(p=(j,l)\), exactly the hypotheses of the source statement
`low.TruncationEstimateAtSourceStatement hKL CL T₁ volM (P j)` (module
`Langlands.Global.AdelicCompactTruncationBaseCases`) for the test form `Φ l` and the inducing
form `φ j`. The conclusion: there are thresholds `R p`, pairing expansions
`expansion p y z L` (for parameters `y`, central points `z` in `low.positiveSplitComponent
low.top` and standard indices `L` of `low`) and sets `generic p` of real parameters such that

1. every `generic p` is open and dense;
2. for every `y ∈ generic p` and every `z`, the expansions describe the weak constant terms of
   `E j (ec j (i y))` and `Φ l` (`low.IsWeakConstantTermPairingExpansion hsmooth hcalc rho hKL z`)
   and every `expansion p y z L` passes the nonvanishing test `IsRegular` (every coroot value of
   every listed exponent is nonzero);
3. for all continuous linear maps `yL j : (Fin n → ℝ) →L[ℝ] (Fin (nL j) → ℝ)` from common
   parameters, every `R₀` with `R p ≤ R₀` for all pairs, every bounded set `B₀` of common
   parameters with `yL j x ∈ generic (j, l)` for all `x ∈ B₀` and all pairs, and every
   \(\delta>0\), there are \(B\ge0\) and \(\varepsilon>0\) such that for every `x ∈ B₀`, every
   pair and every `τ ∈ low.truncationSector eT δ` with `eT.symm τ` regular above `R₀`, the function
   `low.truncatedPairingIntegrand 1 (E j (ec j (i (yL j x)))) (Φ l)` is integrable on
   `low.truncationRegion hKL CL T₁ (eT.symm τ)` for `normOneRationalQuotientHaarMeasure F M`, and
   \[
   \bigl\lvert\Omega^{\mathrm{eT}^{-1}\tau}\bigl(E_j(i\,y_j(x)),\Phi_l\bigr)^{0}
   -\texttt{regularizedPairing}\ \texttt{volM}\ (\texttt{expansion}\ p\ (y_j(x))\ 1)
   \ (\mathrm{eT}^{-1}\tau)\bigr\rvert\le Be^{-\varepsilon\lVert\tau\rVert},
   \]
   with \(y_j(x)=\) `yL j x`.

Here `low.truncatedPairing hKL CL T₁ T 1 E Φ` is the integral of
\(y\mapsto E(\dot y)\overline{\Phi(\dot y)}\) over the characteristic region
`low.truncationRegion hKL CL T₁ T` of the norm-one quotient of \(M_Q\), evaluated at the chosen
representative \(\dot y\) of each class (`Quotient.out`); it is \(\Omega^T\) of Theorem 7.1 for
\(M_Q\) at the central point \(Z=0\). `low.regularizedPairing volM e T` is the finite sum over the
standard indices `L` of `low` of `volM L` times the regularized cone integral of `e L` at `T`, the
totalized closed formula; it is Delorme's \(\omega^T\) of (7.8)–(7.12) (journal pp. 24–25) where
all coroot evaluations of the listed exponents are nonzero and the weights are Delorme's Haar
constants. The sector `low.truncationSector eT δ` is the set of `τ` with `eT.symm τ` in the
coroot span of `low` and \(\alpha(\mathrm{eT}^{-1}\tau)\ge\delta\lVert\tau\rVert\) for the simple
roots \(\alpha\in Q\). As in Theorem 7.1 (ii), the constants depend on the opening \(\delta\) and
on the bounded set `B₀`, which are fixed first.

### Proof

`truncationEstimateAt_iff_forall_source` turns the hypothesis into the source statements. For each
pair \(p=(j,l)\) the source statement for `P j`, `Φ l`, `φ j` and the data of `j` gives a
threshold `R p`, labels `Lab p`, expansions, a function \(\omega_p\) and its domains, such that the
set of `y` with `ec j (i y)` in `low.genericParameterRegion (P j) (Lab p)` is open and dense, the
expansions describe the weak constant terms there and are labelled by `Lab p`, \(\omega_p\) equals
the regularized pairing on that set, and the exponential comparison holds. The module takes this
set as `generic p`. Since the expansions are labelled by `Lab p` and the parameter lies in the
generic region of these labels, `UnitaryPairingExpansion.isRegular_of_mem_genericParameterRegion`
gives `IsRegular`. The uniform bound is `uniformComparisons_of_estimateWitnesses` (module
`Langlands.Global.AdelicLowerComparisonWitnesses`) for the finite family of terms `Iu × Iv`, the
linear maps `yL j`, the functions \(y\mapsto E_j(\mathrm{ec}_j(i\,y))\), the test forms `Φ l`, the
thresholds, expansions, \(\omega_p\) and generic sets above: its hypothesis on \(\omega\) is the
identity of \(\omega_p\) with the regularized pairing at the central point `1`, and its comparison
hypothesis is the exponential comparison of the source statement.

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: Theorem 7.1 (journal p. 25; the estimate (ii) on journal p. 26), (7.1) (journal p. 22),
\(T_{0,M_Q}\) (journal p. 23), (7.8)–(7.12) (journal pp. 24–25), and the use of the induction
hypothesis for the Levi subgroups \(M_Q\) and of the K-finiteness of the data in the proof
(journal p. 29). [Published article](https://doi.org/10.1016/j.aim.2023.109107)
