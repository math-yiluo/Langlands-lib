# Uniform sector comparisons from the witnesses of the truncation estimate

Theorem 7.1 of Delorme (journal p. 25) compares, for a cutoff \(T\) in a regular sector, the
truncated pairing \(\Omega^T_{P_0}(E(\lambda),\Phi)^Z\) of an Eisenstein series with a test
form and the regularized pairing \(\omega^T_{P_0}(E(\lambda),\Phi)^Z\). By Theorem 7.1 (ii)
(journal p. 26), for a fixed positive sector opening \(\delta\) and a fixed bounded set of
imaginary parameters, there are constants such that the error is at most
\(Ce^{-\varepsilon\lVert T\rVert}(1+\lVert Z\rVert)^k\) for all parameters of that set and all
cutoffs of that sector: the constants depend on the opening and on the bounded set. The proof is by induction on the semisimple rank: on
journal p. 29 the theorem is applied to the Levi subgroups \(M_Q\) of proper standard parabolic
subgroups \(Q\), to finitely many Eisenstein series and test forms obtained from the
K-finiteness of the data, at imaginary parameters that depend on the parameter \(\lambda\) of
the ambient series. This module proves the bookkeeping step of that application: finitely many
witnesses of the conclusion of the theorem, evaluated at parameters that depend linearly on a
common parameter, give one comparison at the central point \(Z=0\) with constants uniform over
all terms, all parameters of a bounded set and all cutoffs of a sector. It also proves that the
common parameters whose images are all generic are dense in every open set when the linear maps
are surjective.

Both results are derived steps; neither is stated in the source. The module states and proves
`UniformComparisonsOfEstimateWitnessesStatement` (proved by
`uniformComparisons_of_estimateWitnesses`) and `isOpen_and_subset_closure_generic_preimages`,
with the auxiliary lemmas `IsRegularTruncationParameter.mono` and
`one_add_norm_characterLog_one_pow_le`. It adds no analytic fact about Eisenstein series: the
comparisons are hypotheses.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `𝓕` a standard parabolic family of `G`, with maximal split torus
`𝓕.T` and real torus space `V 𝓕.T`. The statement is made for an arbitrary family; in the proof
of Theorem 7.1 it is applied to the family of a Levi subgroup \(M_Q\).

- `K` is a subgroup of `G(𝔸)` with `hK : IsIwasawaCompact (𝓕.p 𝓕.bot) K`: `K` is compact and
  \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic subgroup \(P_0\).
- `C` is a choice of compact Siegel factors (`CompactFactors`) for the minimal standard
  parabolic: compact sets in the unipotent radical and in the norm-one minimal Levi subgroup,
  and a compact subgroup of `G(𝔸)`.
- `𝓕.truncationRegion hK C T₀ T` (module `Langlands.Global.AdelicTruncatedEisensteinPairing`)
  is the characteristic region \(\mathcal C^G_T\) in the norm-one quotient
  \(G(F)\backslash G(\mathbb A)^1\), for the base point `T₀` and the cutoff `T`.
- `𝓕.truncatedPairingIntegrand Z E Φ` is \(y\mapsto E(\dot y\exp Z)\overline{\Phi(\dot y\exp Z)}\)
  on the norm-one quotient, evaluated at the chosen representative \(\dot y\) of each class
  (`Quotient.out`), where `Z` ranges over the positive split component `𝓕.positiveSplitComponent
  𝓕.top` of the centre and \(\exp Z\) is its image in `G(𝔸)`. The truncated pairing
  `𝓕.truncatedPairing hK C T₀ T Z E Φ` is the integral of this function over the characteristic
  region for `normOneRationalQuotientHaarMeasure F G`; it is
  \(\Omega^T_{P_0}(E,\Phi)^Z\) of Theorem 7.1. The central point `1` corresponds to \(Z=0\).
- `𝓕.UnitaryPairingExpansion Q` is a finite list of unitary exponents with polynomial
  coefficients for the standard index `Q`, and `𝓕.regularizedPairing vol e T` is the finite sum
  over `Q` of `vol Q` times the regularized cone integral of `e Q` at `T`, the totalized closed
  formula; it is Delorme's \(\omega^T_{P_0}\) of (7.8)–(7.12) (journal pp. 24–25) where all
  coroot evaluations of the listed exponents are nonzero and the weights `vol Q` are Delorme's
  Haar constants \(C_Q\).
- `eT : V 𝓕.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates, used for the norm
  \(\lVert T\rVert\) (the sup norm of `eT T`), and `eZ` a choice of real coordinates on the
  real character dual of the top parabolic, used for \(\lVert Z\rVert\) through `characterLog`.
- `𝓕.IsRegularTruncationParameter R T` (module
  `Langlands.Global.AdelicEisensteinTemperedTruncationEstimate`) says that `T` lies in the real
  coroot span of `𝓕` and \(\alpha(T)\ge R\) for every simple relative root \(\alpha\).
- `𝓕.truncationSector eT δ` (module `Langlands.Global.AdelicTruncationSectorGeometry`) is the set
  of coordinate vectors `τ` such that `eT.symm τ` lies in the real coroot span of `𝓕` and
  \(\alpha(\mathrm{eT}^{-1}\tau)\ge\delta\lVert\tau\rVert\) for every simple relative root
  \(\alpha\).

## The statement

`UniformComparisonsOfEstimateWitnessesStatement 𝓕 hK C` says: let `vol` be weights on the
standard indices, `eT`, `eZ` coordinates as above, `T₀` a base point and `R₀` a real number. Let
`Ix` be a finite type of terms, and for each term `i`

- `yL i : (Fin n → ℝ) →L[ℝ] (Fin (nL i) → ℝ)` a continuous linear map from the common
  parameters `x` to the parameters `y` of the term;
- `ψ i y` and `Φ i` functions on `G(𝔸)` (for a witness of Theorem 7.1, the Eisenstein series at
  the imaginary parameter \(iy\) and the test form);
- `R i` a real threshold, `expansion i y Z Q` pairing expansions, a function
  `ω i T Z s` of the cutoff, the central point and a complex parameter `s : Fin (nL i) → ℂ`,
  and a set `generic i` of parameters.

Let `B₀` be a set of common parameters. Assume

1. `B₀` is bounded;
2. `R i ≤ R₀` for every term `i`;
3. `yL i x ∈ generic i` for every `x ∈ B₀` and every term `i`;
4. for every term `i`, every `T` regular above `R i` and every `y ∈ generic i`,
   `ω i T 1 (iy) = 𝓕.regularizedPairing vol (expansion i y 1) T`, where `iy` is the complex
   point \((i\,y_j)_j\);
5. for every term `i`, every \(\delta>0\) and every bounded set `Λ` of parameters of the term
   there are `B > 0`, `ε > 0` and `k : ℕ` such that for every `T` regular above `R i` with
   \(\alpha(T)\ge\delta\lVert\mathrm{eT}\,T\rVert\) for all simple relative roots, every central
   point `Z` and every `y ∈ Λ`, the function `𝓕.truncatedPairingIntegrand Z (ψ i y) (Φ i)` is
   integrable on `𝓕.truncationRegion hK C T₀ T` and
   \[
   \bigl\lvert\Omega^T(\psi_{i,y},\Phi_i)^Z-\omega_i(T,Z,iy)\bigr\rvert
   \le Be^{-\varepsilon\lVert \mathrm{eT}\,T\rVert}\bigl(1+\lVert \mathrm{eZ}(\log Z)\rVert^k\bigr).
   \]

Hypotheses 4 and 5 are, for a fixed Eisenstein family and a fixed test form, the identity of
\(\omega\) with the regularized pairing at \(Z=0\) on the generic set and the exponential
comparison, in the form in which the conclusion of
`EisensteinTemperedTruncationEstimateStatement` (and of its per-compact form
`TruncationEstimateAtStatement`) provides them, with the threshold `R` and the open dense set
`generic` of that conclusion.

Then for every \(\delta>0\) there are \(B\ge0\) and \(\varepsilon>0\) such that for every
`x ∈ B₀`, every term `i` and every `τ ∈ 𝓕.truncationSector eT δ` with `eT.symm τ` regular above
`R₀`, the function `𝓕.truncatedPairingIntegrand 1 (ψ i (yL i x)) (Φ i)` is integrable on
`𝓕.truncationRegion hK C T₀ (eT.symm τ)` and
\[
\bigl\lvert\Omega^{\mathrm{eT}^{-1}\tau}(\psi_{i,y_i(x)},\Phi_i)^{0}
-\texttt{regularizedPairing}(\texttt{expansion}\ i\ (y_i(x))\ 1)(\mathrm{eT}^{-1}\tau)\bigr\rvert
\le Be^{-\varepsilon\lVert\tau\rVert},
\]
with \(y_i(x)=\) `yL i x`.

## Density of the good parameters

`isOpen_and_subset_closure_generic_preimages`: let `Ix` be finite, each `yL i` a surjective
continuous linear map and each `generic i` open and dense. Then for every open set `U` of common
parameters the set \(U'=U\cap\bigcap_i y_i^{-1}(\texttt{generic}\ i)\) is open and
\(U\subseteq\overline{U'}\).

This is the use of the lemma: the comparisons above are available only at common parameters in
\(U'\), where every lower parameter is generic, and a non-strict bound between functions that
are continuous on `U` passes from \(U'\) to every point of `U`.

## Lemmas

- `IsRegularTruncationParameter.mono`: if `R ≤ R'` and `T` is regular above `R'`, then `T` is
  regular above `R`.
- `one_add_norm_characterLog_one_pow_le`: \(1+\lVert\mathrm{eZ}(\log 1)\rVert^k\le2\) for every
  `k`, since \(\log 1=0\) (the value is \(2\) for \(k=0\) and \(1\) otherwise).

## Proof

Fix \(\delta>0\). Each image `yL i '' B₀` is bounded, since a continuous linear map between
finite-dimensional normed spaces is Lipschitz. Hypothesis 5 for the term `i`, the opening
\(\delta\) and \(\Lambda=\) `yL i '' B₀` gives constants \(B_i>0\), \(\varepsilon_i>0\) and
\(k_i\). Let \(\varepsilon_0>0\) be a common lower bound of the finitely many \(\varepsilon_i\)
(their minimum, or \(1\) when there is no term), and \(B=\sum_i 2B_i\ge0\).

Fix `x ∈ B₀`, a term `i` and `τ` as in the conclusion, and put \(T=\mathrm{eT}^{-1}\tau\), so
that \(\lVert\mathrm{eT}\,T\rVert=\lVert\tau\rVert\). By hypothesis 2 and the monotonicity lemma,
`T` is regular above `R i`, and the sector condition on `τ` gives
\(\alpha(T)\ge\delta\lVert\mathrm{eT}\,T\rVert\) for all simple relative roots. Hypothesis 5 at
`T`, the central point `Z = 1` and `y = yL i x ∈ Λ` gives the integrability and the bound
\(B_ie^{-\varepsilon_i\lVert\tau\rVert}(1+\lVert\mathrm{eZ}(\log 1)\rVert^{k_i})\) for the
difference with \(\omega_i(T,1,iy)\). By hypothesis 3, `yL i x ∈ generic i`, so hypothesis 4
replaces \(\omega_i(T,1,iy)\) by the regularized pairing of `expansion i (yL i x) 1` at `T`.
Finally the central weight is at most \(2\), \(e^{-\varepsilon_i\lVert\tau\rVert}\le
e^{-\varepsilon_0\lVert\tau\rVert}\) because \(\varepsilon_0\le\varepsilon_i\), and
\(2B_i\le B\) because all summands are nonnegative.

For the density statement: each preimage \(y_i^{-1}(\texttt{generic}\ i)\) is open, by continuity
of `yL i`, and dense, since a surjective continuous linear map between Banach spaces is an open
map (`ContinuousLinearMap.isOpenMap`) and the preimage of a dense set under a continuous open map
is dense (`Dense.preimage`). A finite intersection of open dense sets is open and dense
(`isOpen_iInter_of_finite`, `dense_iInter_of_isOpen`), and for an open set `U` and a dense set
`D`, `U ⊆ closure (U ∩ D)` (`Dense.open_subset_closure_inter`).

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: Theorem 7.1 (journal p. 25; the estimate (ii) on journal p. 26), (7.8)–(7.12)
(journal pp. 24–25), and the use of the
induction hypothesis for the Levi subgroups \(M_Q\) in the proof (journal p. 29).
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
