# A Levi-level model of a proper shell from factor decompositions

In the proof of Lemma 7.2 (journal p. 26), Delorme writes the integral
\(I_Q^w(T,\lambda)^Z\) of the weak constant terms over the shell of a proper standard parabolic
\(Q\) as an integral over \(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of Levi pairings
\(\Omega^{T}_{P_0\cap M_Q}([E(\lambda)^w_Q]_{M_Q,k},[\Phi^w_Q]_{M_Q,k}^{X+Z})\) (by (7.23),
journal p. 28), where for a function \(\varphi\) on \(G(\mathbb A)\) the function
\(\varphi_{M_P,k}(m)=e^{-\rho(H_P(m))}\varphi(mk)\) on \(M_P(\mathbb A)\) is the one of
section 3.3 (recalled on journal pp. 28–29). On journal p. 29 he uses the induction hypothesis
for \(M_Q\) and \(K\)-finiteness to replace these Levi pairings by the regularized pairings
\(\omega^{T}_{P_0\cap M_Q}\). \(K\)-finiteness enters by writing the restrictions of the weak
constant terms to \(M_Q\), at the split point and at \(k\), as finite combinations of fixed
functions on \(M_Q(\mathbb A)\) with coefficients depending on the split point and on \(k\).

The module `Langlands.Global.AdelicWeakShellLowerCombination` proves the Levi-level model
`HasWeakShellLeviModel` of a proper shell from a finite decomposition of the *normalized
product* of the two functions into lower truncated pairing integrands
(`WeakShellLeviModelOfLowerCombinationStatement`). This module derives that decomposition, and
the integrability and the polynomial bound of its coefficients, from finite decompositions of
the *two functions separately*, which is the form that \(K\)-finiteness gives:

- `normalizedCharacteristicShellLeviFunction_eq_sum_prod`: if `u` and `v` are the half-modulus
  times finite combinations \(\sum_j\alpha_j(y,k)\varphi_j\) and \(\sum_l\beta_l(y,k)\Phi_l\) on
  the norm-one Levi points, the normalized product of `u` and `conj v` is the combination, over
  the pairs `(j, l)`, of the lower truncated pairing integrands of `φ j` and `Φ l` with the
  coefficients \(\alpha_j(y,k)\overline{\beta_l(y,k)}\);
- `WeakShellLeviModelOfFactorDecompositionStatement`, proved by
  `weakShellLeviModel_of_factorDecomposition`: the Levi-level model holds when the two factor
  decompositions are given with measurable, polynomially bounded coefficients, together with
  the averaging identity and the lower comparisons for the pairs.

The module does not construct the decompositions, the lower data or the ambient data from
Eisenstein series, and it does not prove the lower comparisons or the averaging identity; they
are hypotheses of the statement.

## Data and notation

The notation is that of the module `Langlands.Global.AdelicWeakShellLowerCombination`, whose page
describes each item in full; in short:

- `F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
  affine structure morphism, and `fam` a standard parabolic family of `G` (its fields give the
  connected reductivity of `G`, the maximal split torus `fam.T`, the relative roots and coroots
  and the standard parabolics `P_I` with Levi factors `M_I`, indexed by the standard indices
  `Idx`). `J` is a standard index, `M = fam.M J`; the statement assumes that `J` is nonempty.
- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K` (`K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\)); `dk` is its Haar probability measure
  `compactHaarProbability`. `C` is a choice of compact factors, which enters only through the
  lifted shells; its rational covering property is not assumed.
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\); `KM` is the
  inverse image of `K` in \(M_J(\mathbb A)\), with a fixed
  `hKM : IsIwasawaCompact ((low).p (low).bot) KM`; `CM` is a choice of compact factors for `low`.
  For `I ≤ J` (`hI`), \(L_I\) = `fam.intrinsicStandardIndex J I hI` is the standard index of
  `low` with the same simple roots, and `fam.intrinsicNestedLeviIso J I hI` identifies its Levi
  factor with \(M_I\).
- `IsTruncationHaarWeight`: weights `vol` (of `fam`) and `volM` (of `low`) are positive and
  carry the relative coroot product measures to the Haar measures of the norm-one points; they
  stand where Delorme has the constants \(C_Q\) (journal pp. 22 and 24).
- `cutoff = fam.intrinsicLeviTruncationParameter J` is Delorme's \(T\mapsto T-T_Q\) for
  \(Q=P_J\); `T₀` is the lower cutoff, `R₀` a threshold, `IsRegularTruncationParameter R₀ T` says
  that `T` is in the real span of the coroots and \(\alpha(T)\ge R_0\) for the simple roots.
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` are coordinates on the torus space;
  `fam.truncationSector eT δ` and `(low).truncationSector eT δM` are the sectors of coordinate
  vectors `t` with `eT.symm t` in the span of the coroots and
  \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for the simple roots of `fam`,
  respectively of `low`.
- `Y` is the quotient \(P_J(F)\backslash G(\mathbb A)^1\) with quotient Haar measure `dY`;
  `ψ = fam.characteristicShellCoordinates J hK` maps radical, positive split, norm-one Levi and
  compact coordinates \(((r,(b,q)),k)\) to the class of \(r\,b\,q\,k\) in `Y`.
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ` with Lebesgue measure and the sup
  norm; `e = fam.relativeSplitCoordinatesEquiv J` is the coroot-coordinate chart of the positive
  split points of \(P_J\) whose images belong to \(G(\mathbb A)^1\).
- `hm y` is `fam.halfModulus J` at the relative parabolic split point of `e⁻¹ y`: the half-modulus
  \(\delta_{P_J}^{1/2}\) of \(P_J\) at the split point with coordinates `y` (a positive real
  number, Delorme's \(e^{\rho_Q(X)}\)).
- `fam.presentedCharacteristicShellLift J hK C T₀ T S` is the lifted shell of `J` in `Y` between
  the cutoffs `T` and `T + S`.
- For `f : Y → ℂ`, `fam.normalizedCharacteristicShellLeviFunction J hK f b k` is the function on
  the norm-one Levi quotient \(M(F)\backslash M(\mathbb A)^1\) whose value at the class of the
  norm-one point `m` is \(f(\psi((1,(b,m)),k))\) divided by the square of the half-modulus of
  \(P_J\) at the split point of `b`. `dM` is the quotient Haar measure of that quotient.
- `(low).truncatedPairingIntegrand 1 φ Φ` is the function on the norm-one Levi quotient whose
  value at `q` is \(\varphi(\dot q)\overline{\Phi(\dot q)}\), where \(\dot q\) = `Quotient.out q`
  is the chosen representative of `q` in \(M(\mathbb A)^1\); for functions that are not left
  \(M(F)\)-invariant the value depends on that choice. `(low).truncationRegion hKM CM T₀' T'` is
  the characteristic region of `low` and `(low).truncatedPairing hKM CM T₀' T' 1 φ Φ` the integral
  of the integrand over it for `dM` (Delorme's \(\Omega^{T'}_{P_0\cap M_J}(\varphi,\Phi)\) at
  \(Z=0\)).
- `UnitaryPairingExpansion L` is a finite set of unitary exponents with polynomial coefficients
  in the coordinates indexed by the simple roots outside `L`; `eval` gives the exponential
  polynomial and `IsRegular` says that every coroot value of a listed exponent is nonzero.
  `(low).regularizedPairing volM E T'` is the finite sum over the standard indices `L` of `low`
  of `volM L` times the totalized closed formula for the regularized integral of `E L` over the
  negative coroot cone translated to the projection of `T'` (where a coroot evaluation of a
  listed exponent is zero, Lean's convention \(x/0=0\) gives a value without meaning in the
  source). It is Delorme's \(\omega^{T'}_{P_0\cap M_J}=\sum_Lr^{T'}_L\) at \(Z=0\) ((7.9),
  journal p. 25, for \(M_J\)) only when the supplied expansions are the actual exponential
  polynomials of the two forms, all listed coroot evaluations are nonzero and the weights
  `volM L` are the Haar constants \(C_L\); here the data are arbitrary.
- `fam.nestedRelativeSplitAdd hI (y, c')` is the coordinate vector, at the level `I`, of the sum of
  the split vector of `y` for `J` and the split vector of `c'` for \(L_I\) in \(M_J\).
- `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀` is the predicate of the module
  `Langlands.Global.AdelicWeakShellLeviModel` (described in full on its page): the radical
  invariance of `u₀ x` and `v₀`, and a model \(\omega_{x,t,s}(y,k)\) of the normalized inner Levi
  integrals of \(u_{0,x}\overline{v_0}\), uniformly close to them with exponential decay in the
  cutoff, integrable on the split shell and \(K\), whose integral times `vol J` is the sum over
  `I ≤ J` of `vol I` times the relative face integrals of `data x I`.

## The statements

**`normalizedCharacteristicShellLeviFunction_eq_sum_prod`.** Let `Iu`, `Iv` be finite types,
`u v : Y → ℂ`, `α : Iu → X → K → ℂ`, `β : Iv → X → K → ℂ` and functions `φ j`, `Φ l` on
\(M(\mathbb A)\). Assume that for all `y : X`, `k ∈ K` and every norm-one point `m` of
\(M(\mathbb A)\),
\[
u(\psi((1,(e^{-1}y,m)),k))=hm(y)\sum_j\alpha_j(y,k)\,\varphi_j(m),\qquad
v(\psi((1,(e^{-1}y,m)),k))=hm(y)\sum_l\beta_l(y,k)\,\Phi_l(m).
\]
Then for every `y`, `k` and every point `q` of the norm-one Levi quotient,
\[
\text{normalizedCharacteristicShellLeviFunction}\ (u\,\overline v)\ (e^{-1}y)\ k\ q
=\sum_{(j,l)\in Iu\times Iv}\alpha_j(y,k)\,\overline{\beta_l(y,k)}\;
  (\mathrm{low})\text{.truncatedPairingIntegrand}\ 1\ \varphi_j\ \Phi_l\ q .
\]

**`WeakShellLeviModelOfFactorDecompositionStatement fam J hK C hKM`** says: assume that `KM` is
a maximal compact subgroup of \(M_J(\mathbb A)\) (`IsMaximalCompactSubgroup F M KM`), that `CM`
is a choice of compact factors for `low` with the rational covering property
`IsRationalCovering CM` ((7.1), journal p. 22, for \(M_J\)), and that `J` is nonempty. Let

- `vol` be weights with `fam.IsTruncationHaarWeight hK vol` and `volM` weights with
  `(low).IsTruncationHaarWeight hKM volM`;
- `sc : Idx → ℝ≥0` be scales such that, for every `I ≤ J`,
  `normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)` carries the Haar measure of the norm-one
  points of the Levi factor of \(L_I\) in \(M_J\) to `sc I` times the Haar measure of the
  norm-one points of \(M_I\);
- `eT`, `T₀`, `R₀` be as above, \(\delta>0\), and `B₀` a set of parameters `x : Fin n → ℝ`;
- `u₀ : (Fin n → ℝ) → Y → ℂ` and `v₀ : Y → ℂ` be functions, and
  `data x I : fam.UnitaryPairingExpansion I` ambient data for every `x` and every `I`;
- `Iu`, `Iv` be finite types; `α x j : X → K → ℂ` and `β l : X → K → ℂ` factor coefficients;
  `φ x j` and `Φ l` functions on \(M(\mathbb A)\); and `Ei x p L : (low).UnitaryPairingExpansion L`
  lower data for every `x`, every pair `p ∈ Iu × Iv` and every standard index `L` of `low`;

and assume

1. *radical invariance*: \(u_{0,x}(\psi((r,(b,q)),k))=u_{0,x}(\psi((1,(b,q)),k))\) for every
   `x` and all \(r,b,q,k\), and likewise for `v₀`;
2. *regular ambient data*: `(data x I).IsRegular` for every \(x\in B_0\) and every `I ≤ J`;
3. *regular lower data*: `(Ei x p L).IsRegular` for every \(x\in B_0\), every pair `p` and every
   `L`;
4. *factor decomposition of `u₀`*: for every \(x\in B_0\), every `y`, `k` and every norm-one
   point `q` of \(M(\mathbb A)\),
   \(u_{0,x}(\psi((1,(e^{-1}y,q)),k))=hm(y)\sum_{j}\alpha_{x,j}(y,k)\,\varphi_{x,j}(q)\);
5. *factor decomposition of `v₀`*: for every `y`, `k` and every norm-one `q`,
   \(v_0(\psi((1,(e^{-1}y,q)),k))=hm(y)\sum_{l}\beta_l(y,k)\,\Phi_l(q)\);
6. *measurable coefficients*: \((y,k)\mapsto\alpha_{x,j}(y,k)\) is measurable on \(X\times K\)
   (product σ-algebra) for every \(x\in B_0\) and every `j`, and \((y,k)\mapsto\beta_l(y,k)\) for
   every `l`;
7. *polynomial coefficients*: there are \(C_\alpha\ge0\), \(r\in\mathbb N\) with
   \(\lvert\alpha_{x,j}(y,k)\rvert\le C_\alpha(1+\lVert y\rVert)^r\) for all \(x\in B_0\), `j`,
   `y`, `k`, and \(C_\beta\ge0\), \(s\in\mathbb N\) with
   \(\lvert\beta_l(y,k)\rvert\le C_\beta(1+\lVert y\rVert)^s\) for all `l`, `y`, `k`;
8. *averaging*: for every \(x\in B_0\), every `I ≤ J`, every `y : X` and every coordinate vector
   `c'` on the simple roots in `J` outside `I`,
   \[
   \sum_{(j,l)\in Iu\times Iv}\Bigl(\int_K\alpha_{x,j}(y,k)\,\overline{\beta_l(y,k)}\,dk\Bigr)\,
     (Ei\ x\ (j,l)\ L_I)\text{.eval}(c')
     =\mathrm{sc}_I\cdot(\mathrm{data}\ x\ I)\text{.eval}
       \big(\mathrm{nestedRelativeSplitAdd}\ hI\ (y,c')\big);
   \]
9. *lifted-shell integrability*: for every \(x\in B_0\) and all `t`, `s` in
   `fam.truncationSector eT δ` with `eT.symm t` regular above \(R_0\) and
   \(\lVert s\rVert\le\lVert t\rVert\), the product \(u_{0,x}\overline{v_0}\) is integrable on
   `fam.presentedCharacteristicShellLift J hK C T₀ (eT.symm t) (eT.symm s)` for `dY`;
10. *lower comparisons*: for every \(\delta_M>0\) there are \(B\ge0\) and \(\varepsilon>0\) such
    that for every \(x\in B_0\), every pair `p = (j, l)` and every `τ` in
    `(low).truncationSector eT δM` with `eT.symm τ` regular above \(R_0\) for `low`, the
    integrand `(low).truncatedPairingIntegrand 1 (φ x j) (Φ l)` is integrable on
    `(low).truncationRegion hKM CM (cutoff T₀) (eT.symm τ)` for `dM`, and
    \[
    \bigl\lvert(\mathrm{low})\text{.truncatedPairing}\ hKM\ CM\ (\mathrm{cutoff}\ T_0)\
      (\mathrm{eT}^{-1}\tau)\ 1\ \varphi_{x,j}\ \Phi_l
      -(\mathrm{low})\text{.regularizedPairing}\ \mathrm{volM}\ (Ei\ x\ p)\
      (\mathrm{eT}^{-1}\tau)\bigr\rvert\le B e^{-\varepsilon\lVert\tau\rVert}.
    \]

Then `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀` holds.

In Delorme's argument `u₀ x` and `v₀` are the weak constant terms \(E(\lambda)^w_Q\) and
\(\Phi^w_Q\) along \(Q=P_J\) (journal p. 28). Hypotheses 4 and 5 are the finite decompositions
of \([E(\lambda)^w_Q]_{M_Q,k}\) and \([\Phi^w_Q]_{M_Q,k}\) at the split point that his use of
\(K\)-finiteness provides (journal p. 29); the statement does not derive them, nor the
measurability and the polynomial bounds of their coefficients. Hypothesis 10 is the form of
Theorem 7.1 for \(M_Q\) (the induction hypothesis, journal pp. 25 and 29) that the argument uses,
at the lower cutoff \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal p. 23), and hypothesis 8 stands for
Delorme's use of Lemma 3.8 (iv) (journal p. 14) together with the integration over \(K\). The
statement applies to arbitrary functions and data; it has no central variable \(Z\), the lower
comparisons are taken at the same threshold \(R_0\) as the ambient cutoffs, and the empty index
is excluded.

## Proof

*The product decomposition* (`normalizedCharacteristicShellLeviFunction_eq_sum_prod`). Write
`q` as the class of its chosen representative \(\dot q\). By definition the normalized function
at that class is \(hm(y)^{-2}\,u(\psi((1,(e^{-1}y,\dot q)),k))\,
\overline{v(\psi((1,(e^{-1}y,\dot q)),k))}\) (`characteristicShellLeviCoordinates_mk`), and the
two hypotheses rewrite the two values. The half-modulus is a positive real number (by
`halfModulus_eq_sqrt` it is the square root of a character norm, and it is a nonzero parameter
power), so it equals its conjugate and cancels against \(hm(y)^{-2}\). The central translate by
the unit is the identity, so the lower integrand of `φ j` and `Φ l` at `q` is
\(\varphi_j(\dot q)\overline{\Phi_l(\dot q)}\). Expanding the product of the two finite sums
over \(Iu\times Iv\) gives the identity.

*The statement* (`weakShellLeviModel_of_factorDecomposition`). Fix the data and the hypotheses,
take the finite type of terms \(Iu\times Iv\) and the coefficients
\(c_{x,(j,l)}(y,k)=\alpha_{x,j}(y,k)\,\overline{\beta_l(y,k)}\), the functions
\((j,l)\mapsto\varphi_{x,j}\) and \((j,l)\mapsto\Phi_l\) and the lower data `Ei`, and apply
`weakShellLeviModel_of_lowerCombination`. Its standing assumptions and its hypotheses 1, 2, 3,
5, 6 and 9 are the standing assumptions and hypotheses 1, 2, 3, 8, 9 and 10 here. The others:

- *Decomposition* (its hypothesis 7): the product decomposition above, applied to `u₀ x` and
  `v₀` with hypotheses 4 and 5.
- *Polynomial coefficients* (its hypothesis 8): \(\lvert c_{x,(j,l)}(y,k)\rvert
  =\lvert\alpha_{x,j}(y,k)\rvert\,\lvert\beta_l(y,k)\rvert\le C_\alpha C_\beta(1+\lVert
  y\rVert)^{r+s}\) by hypothesis 7.
- *Integrable coefficients* (its hypothesis 4): \(c_{x,p}\) is measurable on \(X\times K\) as a
  product of measurable functions (hypothesis 6; conjugation is continuous). For fixed `y`, the
  function \(k\mapsto c_{x,p}(y,k)\) is measurable (composition with \(k\mapsto(y,k)\)) and
  bounded by \(C_\alpha C_\beta(1+\lVert y\rVert)^{r+s}\), hence integrable for the probability
  measure `dk` (`Integrable.of_bound`). For a compact set `Kx ⊆ X`, Lebesgue measure restricted
  to `Kx` is finite, so the product with `dk` is finite; `Kx` is bounded, say by \(R\), and
  almost every point of the product has its first coordinate in `Kx` (pull back
  `ae_restrict_mem` along the first projection, which is quasi-measure-preserving), so
  \(c_{x,p}\) is bounded almost everywhere by \(C_\alpha C_\beta(1+R)^{r+s}\) and is integrable.

Then `weakShellLeviModel_of_lowerCombination` gives
`fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀`.

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: Lemma 3.8 (journal p. 14); (7.1) (journal p. 22); \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal
p. 23); (7.9) and Theorem 7.1 (journal p. 25); Lemma 7.2 (journal p. 26); (7.23) and the
functions \(\varphi_{M_P,k}\) (journal p. 28); \(I_Q^w(T,\lambda)^Z\), the induction hypothesis
for \(M_Q\) and \(K\)-finiteness (journal p. 29).
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
