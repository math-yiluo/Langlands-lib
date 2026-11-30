# The uniform Levi bound on a proper shell from lower truncation comparisons

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the integral \(I_Q^w(T,\lambda)^Z\) of
the weak constant terms over the shell of a proper standard parabolic \(Q\) as an integral over
\(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of Levi pairings
\(\Omega^{T}_{P_0\cap M_Q}([E(\lambda)^w_Q]_{M_Q,k},[\Phi^w_Q]_{M_Q,k}^{X+Z})\) (by (7.23),
journal p. 28). On journal p. 29 he recalls that Theorem 7.1 holds for \(M_Q\) by the induction
hypothesis and concludes, "using \(K\)-finiteness", that replacing \(\Omega^T_{P_0\cap M_Q}\) by
the regularized pairing \(\omega^T_{P_0\cap M_Q}\) changes the integral by a function of type
(7.21). The cutoff of \(M_Q\) is the projection \(T_{M_Q}=T-T_Q\) of \(T\) (journal p. 23).

This module bounds, uniformly on the split shell, the pointwise error made in replacing the
normalized inner Levi integral by a lower regularized pairing: the difference between the inner
Levi integral of the normalized product, at a split point and a point of \(K\), and a lower
regularized pairing at the ambient cutoff decays exponentially in the ambient cutoff. It derives
this bound, for a nonempty standard index `J`, from:

- a finite decomposition of the normalized product on the Levi quotient into lower truncated
  pairing integrands, with coefficients depending on the split point and on \(k\in K\) and of
  polynomial growth in the split point (the role of \(K\)-finiteness);
- for each term, a comparison of the lower truncated pairing with a lower regularized pairing,
  with exponential decay in the lower cutoff on every lower sector (the role of the induction
  hypothesis for \(M_Q\)).

It states and proves `LeviBoundOfLowerComparisonsStatement` (proved by
`leviBound_of_lowerComparisons`). The module does not construct the decomposition or the lower
data from Eisenstein series, and it does not prove the lower comparisons; they are hypotheses of
the statement. The empty index `J` (the minimal parabolic) is excluded by a hypothesis.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the generic cocharacter, the
relative roots and coroots, and the standard parabolics `P_I` with Levi factors `M_I`, indexed by
the standard indices (sets of simple relative roots). `J` is a standard index with Levi factor
`M = fam.M J`.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\).
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\) for the same
  maximal split torus and cocharacter (module `Langlands.Global.AdelicIntrinsicStandardFamily`);
  its simple relative roots are the roots in `J`. `KM` is the inverse image of `K` under the
  adelic points of the composite \(M_J\to P_J\to G\) (`fam.l J ≫ fam.p J`). The statement is
  made for a fixed `hKM : IsIwasawaCompact ((low).p (low).bot) KM` and assumes that `KM` is a
  maximal compact subgroup of \(M_J(\mathbb A)\) (`IsMaximalCompactSubgroup F M KM`).
- `CM` is a choice of compact factors for `low` with the rational covering property
  `IsRationalCovering CM` ((7.1), journal p. 22, for \(M_J\)).
- `cutoff = fam.intrinsicLeviTruncationParameter J` is the identity minus the projection
  `levelProjection` onto the subspace annihilated by the roots in `J`, along the span of their
  coroots: Delorme's \(T\mapsto T_{M_Q}=T-T_Q\) for \(Q=P_J\) (module
  `Langlands.Global.AdelicIntrinsicLeviTruncationSector`).
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates on the common torus space,
  used for the norm \(\lVert t\rVert\) of a cutoff `T = eT.symm t` of `fam` and of a cutoff of
  `low`. `fam.truncationSector eT δ` is the set of coordinate vectors `t` with `eT.symm t` in the
  real span of the coroots of `fam` and \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for
  all simple relative roots \(\alpha\) of `fam`; `(low).truncationSector eT δM` is the same with
  the coroots and simple roots of `low`. `fam.IsRegularTruncationParameter R₀ T` says that `T`
  lies in the real coroot span of `fam` and \(\alpha(T)\ge R_0\) for every simple relative root;
  likewise for `low`.
- `Y` is the quotient \(P_J(F)\backslash G(\mathbb A)^1\). `X` is the coordinate space
  `fam.relativeSimpleRoots J → ℝ` (one coordinate for each simple relative root outside `J`),
  with the sup norm, and `e = fam.relativeSplitCoordinatesEquiv J` is the coroot-coordinate
  chart of the relative positive split component: it identifies the positive split points of
  \(P_J\) whose images belong to \(G(\mathbb A)^1\) with `X` through the projected simple
  coroots.
- For cutoffs `T`, `S`: `fam.characteristicCorootSplitShell J T S` is the split shell in `X`
  (Delorme's \(\mathfrak a_Q^{G,++}(T+S,T)\) for \(Q=P_J\), in coroot coordinates), and
  `fam.characteristicLeviHeightRegion J hK T₀ T` is the characteristic region of the norm-one
  rational Levi quotient \(M(F)\backslash M(\mathbb A)^1\) (module
  `Langlands.Global.AdelicCharacteristicShellCoordinates`), with its quotient Haar measure
  `dM = normOneRationalQuotientHaarMeasure F M`.
- For `f : Y → ℂ`, `fam.normalizedCharacteristicShellLeviFunction J hK f b k` is the function on
  the Levi quotient whose value at the class of \(q\) is \(f\) at the shell coordinates
  \(((1,(b,q)),k)\) times the inverse square of the half-modulus of \(P_J\) at `b` (module
  `Langlands.Global.AdelicCharacteristicShellIntegral`). Write
  \[
  L_f(T;y,k)=\int_{\text{Levi region of }(T_0,T)}
    \text{normalizedCharacteristicShellLeviFunction}\ f\ (e^{-1}y)\ k\ q\ \,dM(q).
  \]
- For functions \(\varphi,\Phi\) on \(M(\mathbb A)\) (module
  `Langlands.Global.AdelicTruncatedEisensteinPairing`): `(low).truncatedPairingIntegrand 1 φ Φ`
  is the function on \(M(F)\backslash M(\mathbb A)^1\) whose value at `q` is
  \(\varphi(\dot q)\overline{\Phi(\dot q)}\), where \(\dot q\) = `Quotient.out q` is the chosen
  representative of `q` in \(M(\mathbb A)^1\) (the central translate by the unit `1` is the
  identity). `(low).truncationRegion hKM CM T₀' T'` is the characteristic region
  \(\mathcal C^{M_J}_{T'}\) of `low` with lower cutoff `T₀'`, and
  `(low).truncatedPairing hKM CM T₀' T' 1 φ Φ` is the integral of the integrand over it for
  `dM`: Delorme's \(\Omega^{T'}_{P_0\cap M_J}(\varphi,\Phi)\) at the central point \(Z=0\).
- `UnitaryPairingExpansion L` is a finite set of unitary exponents with polynomial coefficients.
  For weights `volM` on the standard indices of `low` and lower data `E` on them,
  `(low).regularizedPairing volM E T'` is the weighted finite sum, over the standard indices `L`
  of `low`, of `volM L` times the value of `E L` under the totalized closed formula for the
  regularized integral over the negative coroot cone translated to the projection of `T'`. That
  formula divides by the coroot evaluations \(\langle\lambda,\check\alpha\rangle\) of the
  listed exponents; where one of them is zero, the value follows Lean's convention
  \(x/0=0\) and has no meaning in the source. The sum is a formula in the supplied data only. If
  the supplied expansions are the actual normalized weak-pairing exponential polynomials
  \(p_L\) of the two chosen forms (the profiles that (7.9), journal p. 25, regularizes), all
  listed coroot evaluations are nonzero, and the weights `volM L` are the constants of the Haar
  normalization (Delorme's \(C_L\) in his normalization), then the sum is Delorme's
  \(\omega^{T'}_{P_0\cap M_J}\) of those forms ((7.9) for \(M_J\), with the meromorphic value
  of the integral, journal p. 24); at singular parameters the source defines the value by
  analytic continuation (Theorem 7.1 (i)), which this module does not use. Without the first
  condition there is no such identification: for instance, the constant polynomial \(1\) at
  exponent \(0\) on the top index and empty data elsewhere give the positive weight of the top
  index, whatever the forms are. In this statement the weights `volM` are arbitrary real
  numbers and the lower data are arbitrary; the totalized formula is an input of the bound as it
  stands.

## The statement

`LeviBoundOfLowerComparisonsStatement fam J hK hKM` says: assume `KM` is a maximal compact
subgroup of \(M_J(\mathbb A)\), `CM` is rationally covering, and `J` is nonempty. Let `volM` be
weights on the standard indices of `low`, `eT`, `T₀`, `R₀` as above, and `δ > 0`. Let `B₀` be a
set of parameters `x : Fin n → ℝ`, let `u₀ : (Fin n → ℝ) → Y → ℂ` and `v₀ : Y → ℂ`, and let
`E x y k L : (low).UnitaryPairingExpansion L` be lower data for every parameter `x`, split point
`y : X`, `k ∈ K` and standard index `L` of `low`. Let `Ix` be a finite type, and for each
parameter `x` and `i ∈ Ix` let `c x i : X → K → ℂ` be coefficients, `φ x i`, `Φ x i` functions on
\(M(\mathbb A)\), and `Ei x i L` lower data. Assume:

1. *decomposition*: for every \(x\in B_0\), every `y`, `k` and every point `q` of the Levi
   quotient,
   \[
   \text{normalizedCharacteristicShellLeviFunction}\ (u_{0,x}\overline{v_0})\ (e^{-1}y)\ k\ q
   =\sum_{i\in Ix} c_{x,i}(y,k)\,\varphi_{x,i}(\dot q)\overline{\Phi_{x,i}(\dot q)};
   \]
2. *the same combination of regularized pairings*: for every \(x\in B_0\), all `y`, `k` and
   every cutoff `T'`,
   `(low).regularizedPairing volM (E x y k) T'` \(=\sum_i c_{x,i}(y,k)\)
   `(low).regularizedPairing volM (Ei x i) T'`;
3. *polynomial coefficients*: there are \(C_c\ge0\) and \(r\in\mathbb N\) with
   \(\lvert c_{x,i}(y,k)\rvert\le C_c(1+\lVert y\rVert)^r\) for all \(x\in B_0\), `i`, `y`, `k`;
4. *lower comparisons*: for every \(\delta_M>0\) there are \(B\ge0\) and \(\varepsilon>0\) such
   that for every \(x\in B_0\), every `i` and every `τ` in `(low).truncationSector eT δM` with
   `eT.symm τ` regular above \(R_0\) for `low`, the integrand
   `(low).truncatedPairingIntegrand 1 (φ x i) (Φ x i)` is integrable on
   `(low).truncationRegion hKM CM (cutoff T₀) (eT.symm τ)` for `dM`, and
   \[
   \bigl\lvert(\mathrm{low})\text{.truncatedPairing}\ hKM\ CM\ (\mathrm{cutoff}\ T_0)\
     (\mathrm{eT}^{-1}\tau)\ 1\ \varphi_{x,i}\ \Phi_{x,i}
     -(\mathrm{low})\text{.regularizedPairing}\ \mathrm{volM}\ (Ei\ x\ i)\
     (\mathrm{eT}^{-1}\tau)\bigr\rvert\le B e^{-\varepsilon\lVert\tau\rVert}.
   \]

Then there are constants \(B_\omega\ge0\) and \(\varepsilon'>0\) such that for every
\(x\in B_0\), all `t`, `s` in `fam.truncationSector eT δ` with `T = eT.symm t` regular above
\(R_0\) and \(\lVert s\rVert\le\lVert t\rVert\), every `y` in
`fam.characteristicCorootSplitShell J T (eT.symm s)` and every \(k\in K\),
\[
\bigl\lvert L_{u_{0,x}\overline{v_0}}(T;y,k)
  -(\mathrm{low})\text{.regularizedPairing}\ \mathrm{volM}\ (E\,x\,y\,k)\ T\bigr\rvert
  \le B_\omega e^{-\varepsilon'\lVert t\rVert}.
\]
This bounds the pointwise error, at every point of the split shell and every \(k\in K\), made in
replacing the normalized inner Levi integral by the lower regularized pairing of `E x y k` at the
ambient cutoff. The statement is pointwise in the split point and in \(k\): it has no
measurability or integrability premise in those variables. When both outer functions
\((y,k)\mapsto L_{u_{0,x}\overline{v_0}}(T;y,k)\) and
\((y,k)\mapsto(\mathrm{low})\text{.regularizedPairing}\ \mathrm{volM}\ (E\,x\,y\,k)\ T\) are
integrable over the split shell times \(K\) for the shell measure, integrating the pointwise
bound bounds the difference of the two shell integrals by \(B_\omega e^{-\varepsilon'\lVert
t\rVert}\) times the measure of the shell; this module does not prove that integrated form (in
Delorme's argument, journal p. 29, it uses the actual weak terms and the volume bound (7.19)).

In Delorme's argument, `u₀ x` and `v₀` are the weak constant terms \(E(\lambda)^w_Q\) and
\(\Phi^w_Q\) along \(Q=P_J\), and \(K\)-finiteness writes their normalized restrictions to
\(M_Q\) at \(k\), translated by the split point, as finite combinations as in hypothesis 1;
hypothesis 4 is the form of Theorem 7.1 for \(M_Q\) (the induction hypothesis, journal p. 29)
that the argument uses, at the lower cutoff \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal p. 23). The
statement applies to arbitrary functions and data; it has no central variable \(Z\), and the
lower comparisons are taken at the same threshold \(R_0\) as the ambient cutoffs.

## Proof

*Lower weights do not see the split part* (`intrinsic_weightCoordinate_cutoff`,
`intrinsic_regularizedPairing_cutoff`). The simple roots of `low` are the roots in `J`
(`intrinsicStandardRootData`), and `levelProjection` takes values in the subspace annihilated by
them, so every fundamental weight coordinate of `low` has the same value at `cutoff x` and at
`x`. The lower regularized pairing depends on its cutoff only through these coordinates, hence
`(low).regularizedPairing volM E (cutoff x) = (low).regularizedPairing volM E x`.

*The Levi region* (`characteristicLeviHeightRegion_eq_intrinsic`). By
`intrinsicLeviCharacteristicRegion` (module `Langlands.Global.AdelicIntrinsicLeviIwasawaHeight`),
for `KM` maximal compact, the coroots of `low` and the rationally covering `CM`,
`fam.characteristicLeviHeightRegion J hK T₀ T` equals
`(low).truncationRegion hKM CM (cutoff T₀) (cutoff T)`.

*The split shell lies in a box* (`characteristicCorootSplitShell_weight_bounds`,
`exists_norm_le_of_mem_characteristicCorootSplitShell`). For `y` in the split shell between `T`
and `T + S`, the split vector \(Y\) of `y` is annihilated by the roots in `J`, and
\(\beta(Y-\pi_J T)>0\) for the simple roots \(\beta\) outside `J`, so \(Y-\pi_J T\) is
nonnegative on all simple roots and each fundamental weight \(\varpi_\alpha\), \(\alpha\notin J\),
is nonnegative on it; the upper face of the shell gives
\(\varpi_\alpha(Y-\pi_J(T+S))\le0\). Since \(\varpi_\alpha\) vanishes on the coroots of `J`,
\(\varpi_\alpha(\pi_J v)=\varpi_\alpha(v)\), and \(y_\alpha=\varpi_\alpha(Y)\) by
`relativeSplitVector_weight`. Hence
\(\varpi_\alpha(T)\le y_\alpha\le\varpi_\alpha(T+S)\). With
\(A=1+\sum_\alpha\lVert\varpi_\alpha\circ\mathrm{eT}^{-1}\rVert\) this gives
\(\lVert y\rVert\le A(\lVert\mathrm{eT}\,T\rVert+\lVert\mathrm{eT}\,S\rVert)\).

*Polynomial absorption.* For \(\varepsilon_1>0\) and \(r\in\mathbb N\), the inequality
\(x^r/r!\le e^x\) at \(x=\tfrac{\varepsilon_1}{2}(1+R)\) gives a constant \(C_p\ge0\) with
\((1+R)^re^{-\varepsilon_1R}\le C_pe^{-\varepsilon_1R/2}\) for \(R\ge0\).

*Main argument.* Since `J` is nonempty, `intrinsicLeviTruncationSector` gives \(C_s,D_s>0\)
such that for `t` in `fam.truncationSector eT δ` the lower cutoff
\(\tau=\mathrm{eT}(\mathrm{cutoff}(\mathrm{eT}^{-1}t))\) lies in
`(low).truncationSector eT (δ / Cs)` and \(\lVert\tau\rVert\ge(\delta/D_s)\lVert t\rVert\).
Apply hypothesis 4 with \(\delta_M=\delta/C_s\) to get \(B\), \(\varepsilon\), and put
\(\varepsilon_1=\varepsilon\delta/D_s\). Fix `x`, `t`, `s`, `y`, `k` as in the conclusion. By
`isRegularTruncationParameter_intrinsicLevi`, `cutoff T` is regular above \(R_0\) for `low`, so
hypothesis 4 applies at \(\tau\). By the Levi region identity and hypothesis 1, the inner Levi
integral is the integral over `(low).truncationRegion hKM CM (cutoff T₀) (cutoff T)` of
\(\sum_ic_{x,i}(y,k)\varphi_{x,i}\overline{\Phi_{x,i}}\); the terms are integrable there by
hypothesis 4, so the integral is \(\sum_ic_{x,i}(y,k)\) times the lower truncated pairings at
`cutoff T`. By hypothesis 2 and the invariance of the lower regularized pairings under `cutoff`,
the difference to be bounded is
\(\sum_ic_{x,i}(y,k)\,(\Omega_i-\omega_i)\), where \(\Omega_i\), \(\omega_i\) are the lower
truncated and regularized pairings of the `i`-th term at `cutoff T`. Each term is bounded by
\[
C_c(1+\lVert y\rVert)^r\,Be^{-\varepsilon\lVert\tau\rVert}
\le C_c(1+2A)^r(1+\lVert t\rVert)^r\,Be^{-\varepsilon_1\lVert t\rVert},
\]
using \(\lVert y\rVert\le A(\lVert t\rVert+\lVert s\rVert)\le2A\lVert t\rVert\) and
\(1+2A\lVert t\rVert\le(1+2A)(1+\lVert t\rVert)\). Summing over `Ix` and absorbing the
polynomial factor gives the conclusion with
\(B_\omega=\lvert Ix\rvert\,C_c(1+2A)^rBC_p\) and \(\varepsilon'=\varepsilon_1/2\).

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: (7.1) (journal p. 22); \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal p. 23); (7.9) and Theorem 7.1
(journal p. 25); Lemma 7.2 (journal p. 26); (7.23) (journal p. 28); the induction hypothesis for
\(M_Q\), \(K\)-finiteness and \(J_Q(T,\lambda)^Z\) (journal p. 29).
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
