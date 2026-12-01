# A Levi-level model of a proper shell from lower truncation comparisons

In the proof of Lemma 7.2 (journal p. 26), Delorme treats the shell of a proper standard
parabolic \(Q\) by writing the integral \(I_Q^w(T,\lambda)^Z\) of the weak constant terms over
the shell as an integral over \(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of Levi pairings
\(\Omega^{T}_{P_0\cap M_Q}\) (by (7.23), journal p. 28). On journal p. 29 he uses the induction
hypothesis for \(M_Q\) and \(K\)-finiteness to replace these Levi pairings by the regularized
pairings \(\omega^{T}_{P_0\cap M_Q}\), and then writes the result \(J_Q(T,\lambda)^Z\) as a sum
over the standard parabolics \(P_1\subseteq Q\) of regularized integrals of the exponential
polynomials \(p_{P_1}\).

Three modules treat parts of this step for one standard index `J`:

- `Langlands.Global.AdelicWeakShellLowerData` proves the predicate `HasWeakShellLeviModel` of the
  module `Langlands.Global.AdelicWeakShellLeviModel` when the model of the inner Levi integrals
  is the lower regularized pairing of lower data `E x y k` that have fixed exponents, integrable
  coefficients and the correct average over \(K\), and when a uniform Levi bound holds
  (`WeakShellLeviModelOfLowerDataStatement`);
- `Langlands.Global.AdelicWeakShellLowerComparison` proves that uniform Levi bound from a finite
  decomposition of the normalized product into lower truncated pairing integrands, with
  polynomially bounded coefficients, and from comparisons of the lower truncated pairings of the
  terms with lower regularized pairings (`LeviBoundOfLowerComparisonsStatement`);
- `Langlands.Global.AdelicPairingExpansionCombination` forms finite linear combinations of
  pairing expansions and proves that the regularized pairing, the exponents, a bound on the
  monomial supports and integrals in the scalars behave linearly
  (`PairingExpansionCombinationStatement`).

This module composes them. For a nonempty standard index `J` it takes as lower data at the split
point `y` and the point `k` of \(K\) the combination \(\sum_ic_{x,i}(y,k)\,Ei_{x,i}\) of fixed
lower data `Ei x i` with the coefficients of the decomposition, and proves that `u₀`, `v₀` and
the ambient data have a Levi-level model on `J` (`WeakShellLeviModelOfLowerCombinationStatement`,
proved by `weakShellLeviModel_of_lowerCombination`). The module does not construct the
decomposition, the lower data or the ambient data from Eisenstein series, and it does not prove
the lower comparisons or the averaging identity; they are hypotheses of the statement.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the generic cocharacter, the
relative roots and coroots, and the standard parabolics `P_I` with Levi factors `M_I`, indexed by
the standard indices `Idx` (sets of simple relative roots). `J` is a standard index, with Levi
factor `M = fam.M J`; the statement assumes that `J` is nonempty.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\). `dk`
  is the Haar probability measure `compactHaarProbability` of `K`.
- `C` is a choice of compact factors (compact sets \(\Omega_N\subseteq N_0(\mathbb A)\),
  \(\Omega_M\subseteq M_0(\mathbb A)^1\) and a compact subgroup of \(G(\mathbb A)\)); it enters
  only through the lifted shells. The statement does not assume the rational coverings (7.1) of
  `C`.
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\) for the same
  maximal split torus and cocharacter (module `Langlands.Global.AdelicIntrinsicStandardFamily`);
  its simple relative roots are the roots in `J`. `KM` is the inverse image of `K` under the
  adelic points of the composite \(M_J\to P_J\to G\) (`fam.l J ≫ fam.p J`). The statement is
  made for a fixed `hKM : IsIwasawaCompact ((low).p (low).bot) KM` (`KM` is compact and is an
  Iwasawa subgroup for the minimal standard parabolic of `low`) and assumes that `KM` is a
  maximal compact subgroup of \(M_J(\mathbb A)\) (`IsMaximalCompactSubgroup F M KM`).
- `CM` is a choice of compact factors for `low` with the rational covering property
  `IsRationalCovering CM` ((7.1), journal p. 22, for \(M_J\)).
- For `I ≤ J` (`hI`), \(L_I\) = `fam.intrinsicStandardIndex J I hI` is the standard index of `low`
  given by the same set of simple roots. `fam.intrinsicNestedLeviIso J I hI` is the isomorphism
  of the Levi factor of \(L_I\) in \(M_J\) with \(M_I\), over the ambient group, and
  `normOnePointsIso` is the induced isomorphism of the norm-one adelic points (module
  `Langlands.Global.AdelicNormOneQuotientIso`).
- `IsTruncationHaarWeight` (module `Langlands.Global.AdelicTruncationHaarWeight`): a function
  `vol` on the standard indices with `fam.IsTruncationHaarWeight hK vol` has `vol I > 0`, and the
  coordinate map `fam.relativeCorootGroupCoordinates I hK` carries `vol I` times the relative
  coroot product measure `fam.relativeCorootGroupMeasure I hK` to the Haar measure of the
  norm-one points \(G(\mathbb A)^1\). These weights stand where Delorme has the constants
  \(C_Q=\mathrm{vol}(\mathfrak a_Q^G/L_Q)\) (journal pp. 22 and 24). The same holds for `low`
  and `hKM`.
- `cutoff = fam.intrinsicLeviTruncationParameter J` is the identity minus the projection
  `levelProjection` onto the subspace annihilated by the roots in `J`, along the span of their
  coroots: Delorme's \(T\mapsto T_{M_Q}=T-T_Q\) for \(Q=P_J\) (module
  `Langlands.Global.AdelicIntrinsicLeviTruncationSector`).
- `T₀ : V fam.T` is the lower cutoff of the characteristic regions and `R₀` a real threshold.
  `fam.IsRegularTruncationParameter R₀ T` says that `T` lies in the real span of the relative
  coroots of `fam` and \(\alpha(T)\ge R_0\) for every simple relative root \(\alpha\); likewise
  for `low`.
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates on the common torus space,
  used for the norm \(\lVert t\rVert\) of a cutoff `T = eT.symm t` of `fam` and of a cutoff of
  `low`. `fam.truncationSector eT δ` is the set of coordinate vectors `t` with `eT.symm t` in the
  real span of the coroots of `fam` and \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for
  all simple relative roots \(\alpha\) of `fam`; `(low).truncationSector eT δM` is the same with
  the coroots and simple roots of `low`.
- `Y` is the quotient \(P_J(F)\backslash G(\mathbb A)^1\) with its quotient Haar measure `dY`,
  and `ψ = fam.characteristicShellCoordinates J hK` maps radical, positive split, norm-one Levi
  and compact coordinates \(((r,(b,q)),k)\) to the class of the product \(r\,b\,q\,k\) in `Y`.
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ` (one coordinate for each simple
  relative root outside `J`) with Lebesgue measure and the sup norm, and
  `e = fam.relativeSplitCoordinatesEquiv J` is the coroot-coordinate chart of the relative
  positive split component: it identifies the positive split points of \(P_J\) whose images
  belong to \(G(\mathbb A)^1\) with `X` through the projected simple coroots.
- For cutoffs `T`, `S`: `fam.presentedCharacteristicShellLift J hK C T₀ T S` is the lifted shell
  of `J` in `Y` between the cutoffs `T` and `T + S`.
- For `f : Y → ℂ`, `fam.normalizedCharacteristicShellLeviFunction J hK f b k` is the function on
  the norm-one rational Levi quotient \(M(F)\backslash M(\mathbb A)^1\) whose value at the class
  of \(q\) is \(f(\psi((1,(b,q)),k))\) times the inverse square of the half-modulus of \(P_J\) at
  `b` (module `Langlands.Global.AdelicCharacteristicShellIntegral`). `dM` is the quotient Haar
  measure `normOneRationalQuotientHaarMeasure F M` of that quotient.
- For functions \(\varphi,\Phi\) on \(M(\mathbb A)\) (module
  `Langlands.Global.AdelicTruncatedEisensteinPairing`): `(low).truncatedPairingIntegrand 1 φ Φ`
  is the function on \(M(F)\backslash M(\mathbb A)^1\) whose value at `q` is
  \(\varphi(\dot q)\overline{\Phi(\dot q)}\), where \(\dot q\) = `Quotient.out q` is the chosen
  representative of `q` in \(M(\mathbb A)^1\) (the central translate by the unit `1` is the
  identity). `(low).truncationRegion hKM CM T₀' T'` is the characteristic region
  \(\mathcal C^{M_J}_{T'}\) of `low` with lower cutoff `T₀'`, and
  `(low).truncatedPairing hKM CM T₀' T' 1 φ Φ` is the integral of the integrand over it for
  `dM`: Delorme's \(\Omega^{T'}_{P_0\cap M_J}(\varphi,\Phi)\) at the central point \(Z=0\).
- `UnitaryPairingExpansion L` is a finite set `exponents` of unitary exponents with polynomial
  coefficients (`coefficient λ`) in coordinates indexed by the simple roots outside `L`; `eval`
  gives the exponential polynomial, and `IsRegular` says that every coroot value
  \(\langle\lambda,\check\alpha_L\rangle\) of a listed exponent is nonzero.
  `UnitaryPairingExpansion.combination a e` (module
  `Langlands.Global.AdelicPairingExpansionCombination`) is \(\sum_ia_ie_i\): its exponents are the
  union of the exponents of the `e i`, and the coefficient of \(\lambda\) is the sum of
  `a i` times the coefficient of \(\lambda\) in `e i` over the `i` that list \(\lambda\).
- For weights `volM` on the standard indices of `low` and lower data `E` on them,
  `(low).regularizedPairing volM E T'` is the finite sum, over the standard indices `L` of `low`,
  of `volM L` times the totalized closed formula for the regularized integral of `E L` over the
  negative coroot cone translated to the projection of `T'`. That formula divides by the coroot
  evaluations of the listed exponents; where one of them is zero, the value follows Lean's
  convention \(x/0=0\) and has no meaning in the source. It is Delorme's
  \(\omega^{T'}_{P_0\cap M_J}=\sum_Lr^{T'}_L\) at the central point \(Z=0\) ((7.9), journal
  p. 25, for \(M_J\)) only when the supplied expansions are the actual exponential polynomials of the two
  forms, all listed coroot evaluations are nonzero and the weights `volM L` are the Haar
  constants \(C_L\). In this statement the data are arbitrary and the formula is used as it
  stands.
- `fam.nestedRelativeSplitAdd hI (y, c)` is the coordinate vector, at the level `I`, of the sum
  of the split vector of `y` for `J` in `G` and the split vector of `c` for \(L_I\) in \(M_J\)
  (module `Langlands.Global.AdelicNestedSplitHaarCoordinates`).
- `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀` is the predicate of the module
  `Langlands.Global.AdelicWeakShellLeviModel` (its page describes it in full). It asks for the
  radical invariance of `u₀ x` (every `x`) and `v₀`, and for a function
  \(\omega_{x,t,s}(y,k)\) and constants \(B_\omega\ge0\), \(\varepsilon>0\) such that, for
  every \(x\in B_0\) and all `t`, `s` in `fam.truncationSector eT δ` with `T = eT.symm t`
  regular above \(R_0\) and \(\lVert s\rVert\le\lVert t\rVert\): \(u_{0,x}\overline{v_0}\) is
  integrable on the lifted shell between `T` and `T + eT.symm s`; \(\omega_{x,t,s}(\cdot,k)\) is
  integrable on the split shell `fam.characteristicCorootSplitShell J T (eT.symm s)` for almost
  every `k`, and its split-shell integral is integrable in `k`; the normalized inner Levi
  integral of \(u_{0,x}\overline{v_0}\) at `(e⁻¹ y, k)` over the Levi characteristic region of
  \((T_0,T)\) differs from \(\omega_{x,t,s}(y,k)\) by at most
  \(B_\omega e^{-\varepsilon\lVert t\rVert}\) for every `y` in the split shell and every `k`; and
  `vol J` times the integral of \(\omega_{x,t,s}\) over the split shell and \(K\) equals the sum
  over `I ≤ J` of `vol I` times the relative face integral of `data x I` between `T` and
  `T + eT.symm s`.

## The statement

`WeakShellLeviModelOfLowerCombinationStatement fam J hK C hKM` says: assume that `KM` is a
maximal compact subgroup of \(M_J(\mathbb A)\), that `CM` is a rationally covering choice of
compact factors for `low`, and that `J` is nonempty. Let

- `vol` be weights with `fam.IsTruncationHaarWeight hK vol` and `volM` weights with
  `(low).IsTruncationHaarWeight hKM volM`;
- `sc : Idx → ℝ≥0` be scales such that, for every `I ≤ J`,
  `normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)` carries the Haar measure of the norm-one
  points of the Levi factor of \(L_I\) in \(M_J\) to `sc I` times the Haar measure of the
  norm-one points of \(M_I\);
- `eT`, `T₀`, `R₀` be as above, \(\delta>0\), and `B₀` a set of parameters `x : Fin n → ℝ`;
- `u₀ : (Fin n → ℝ) → Y → ℂ` and `v₀ : Y → ℂ` be functions on `Y`, and
  `data x I : fam.UnitaryPairingExpansion I` ambient data for every parameter `x` and every
  standard index `I`;
- `Ix` be a finite type of terms, and for every parameter `x` and every `i ∈ Ix` let
  `c x i : X → K → ℂ` be coefficients, `φ x i`, `Φ x i` functions on \(M(\mathbb A)\), and
  `Ei x i L : (low).UnitaryPairingExpansion L` lower data on the standard indices `L` of `low`;

and assume

1. *radical invariance*: \(u_{0,x}(\psi((r,(b,q)),k))=u_{0,x}(\psi((1,(b,q)),k))\) for every
   `x` and all \(r,b,q,k\), and likewise for `v₀`;
2. *regular ambient data*: `(data x I).IsRegular` for every \(x\in B_0\) and every `I ≤ J`;
3. *regular lower data*: `(Ei x i L).IsRegular` for every \(x\in B_0\), every `i` and every `L`;
4. *integrable coefficients*: for every \(x\in B_0\) and every `i`, the function
   \(k\mapsto c_{x,i}(y,k)\) is integrable for `dk` for every `y : X`, and the function
   \((y,k)\mapsto c_{x,i}(y,k)\) is integrable on \(X\times K\) for the product of Lebesgue
   measure restricted to `Kx` and `dk`, for every compact set `Kx ⊆ X`;
5. *averaging*: for every \(x\in B_0\), every `I ≤ J`, every `y : X` and every coordinate vector
   `c'` on the simple roots in `J` outside `I`,
   \[
   \sum_{i\in Ix}\Bigl(\int_Kc_{x,i}(y,k)\,dk\Bigr)\,(Ei\ x\ i\ L_I)\text{.eval}(c')
     =\mathrm{sc}_I\cdot(\mathrm{data}\ x\ I)\text{.eval}
       \big(\mathrm{nestedRelativeSplitAdd}\ hI\ (y,c')\big);
   \]
6. *lifted-shell integrability*: for every \(x\in B_0\) and all `t`, `s` in
   `fam.truncationSector eT δ` with `T = eT.symm t` regular above \(R_0\) and
   \(\lVert s\rVert\le\lVert t\rVert\), the product \(u_{0,x}\,\overline{v_0}\) is integrable on
   `fam.presentedCharacteristicShellLift J hK C T₀ T (eT.symm s)` for `dY`;
7. *decomposition*: for every \(x\in B_0\), every `y`, `k` and every point `q` of the Levi
   quotient,
   \[
   \text{normalizedCharacteristicShellLeviFunction}\ (u_{0,x}\overline{v_0})\ (e^{-1}y)\ k\ q
   =\sum_{i\in Ix} c_{x,i}(y,k)\,\varphi_{x,i}(\dot q)\overline{\Phi_{x,i}(\dot q)};
   \]
8. *polynomial coefficients*: there are \(C_c\ge0\) and \(r\in\mathbb N\) with
   \(\lvert c_{x,i}(y,k)\rvert\le C_c(1+\lVert y\rVert)^r\) for all \(x\in B_0\), `i`, `y`, `k`;
9. *lower comparisons*: for every \(\delta_M>0\) there are \(B\ge0\) and \(\varepsilon>0\) such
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

Then `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀` holds.

In Delorme's argument, `u₀ x` and `v₀` are the weak constant terms \(E(\lambda)^w_Q\) and
\(\Phi^w_Q\) along \(Q=P_J\) (journal p. 28), and \(K\)-finiteness writes their normalized
restrictions to \(M_Q\) at \(k\), translated by the split point, as finite combinations as in
hypothesis 7 (journal p. 29). Hypothesis 9 is the form of Theorem 7.1 for \(M_Q\) (the induction
hypothesis, journal p. 29) that the argument uses, at the lower cutoff
\(T_{0,M_Q}=T_0-T_{0,Q}\) (journal p. 23), and hypothesis 5 stands for Delorme's use of
Lemma 3.8 (iv) (journal p. 14) together with the integration over \(K\). The statement applies
to arbitrary functions and data; it has no central variable \(Z\), and the lower comparisons are
taken at the same threshold \(R_0\) as the ambient cutoffs. The empty index (the minimal
parabolic, where the lower family has rank zero and the lower sectors reduce to the origin) is
excluded.

## Proof

Fix the data and the hypotheses. Put
\[
E\,x\,y\,k\,L=\text{combination}\ \bigl(i\mapsto c_{x,i}(y,k)\bigr)\
  \bigl(i\mapsto Ei\ x\ i\ L\bigr),
\]
the lower data at the split point `y` and at `k`.

*The uniform Levi bound.* By `regularizedPairing_combination` (module
`Langlands.Global.AdelicPairingExpansionCombination`), for every cutoff `T'`,
`(low).regularizedPairing volM (E x y k) T'` \(=\sum_ic_{x,i}(y,k)\)
`(low).regularizedPairing volM (Ei x i) T'`. This is hypothesis 2 of
`LeviBoundOfLowerComparisonsStatement`; its hypotheses 1, 3 and 4 are hypotheses 7, 8 and 9
here, and its standing assumptions are the maximality of `KM`, the rational covering of `CM` and
the nonemptiness of `J`. Hence `leviBound_of_lowerComparisons` gives constants
\(B_\omega\ge0\), \(\varepsilon'>0\) such that, for every \(x\in B_0\), all `t`, `s` as in
hypothesis 6, every `y` in the split shell `fam.characteristicCorootSplitShell J T (eT.symm s)`
and every \(k\in K\), the normalized inner Levi integral of \(u_{0,x}\overline{v_0}\) at
`(e⁻¹ y, k)` over the Levi characteristic region of \((T_0,T)\) differs from
`(low).regularizedPairing volM (E x y k) T` by at most \(B_\omega e^{-\varepsilon'\lVert
t\rVert}\). This is hypothesis 7 of `WeakShellLeviModelOfLowerDataStatement`.

*The remaining hypotheses of `WeakShellLeviModelOfLowerDataStatement`*, with the exponent sets
\(\Lambda_{x,L}=\bigcup_i\) `(Ei x i L).exponents` and the monomial sets \(\sigma_{x,L}\) = the
union over `i` and over the exponents \(\mu\) listed by `Ei x i L` of the monomial supports of
the coefficients of \(\mu\) in `Ei x i L`. Neither set depends on `y` or `k`.

- Its hypotheses 1, 2 and 6 are hypotheses 1, 2 and 6 here.
- *Fixed shape* (its hypothesis 3): `exponents_combination` gives
  `(E x y k L).exponents` \(=\Lambda_{x,L}\); `isRegular_combination` and hypothesis 3 give the
  regularity; `support_coefficient_combination_subset_biUnion` puts the monomials of every
  coefficient of `E x y k L` in \(\sigma_{x,L}\).
- *Integrable coefficients* (its hypothesis 4): `integrable_coeff_coefficient_combination`,
  applied once to the measure `dk` on `K` with the scalars \(k\mapsto c_{x,i}(y,k)\), and once to
  the product of Lebesgue measure on `Kx` and `dk` on \(X\times K\) with the scalars
  \((y,k)\mapsto c_{x,i}(y,k)\), using hypothesis 4.
- *Averaging* (its hypothesis 5): `integral_eval_combination` with the measure `dk` and
  hypothesis 4 rewrites \(\int_K(E\,x\,y\,k\,L_I)\text{.eval}(c')\,dk\) as the left side of
  hypothesis 5, which is the required right side.

Then `weakShellLeviModel_of_lowerData` (module `Langlands.Global.AdelicWeakShellLowerData`),
applied to `vol`, `volM`, `sc`, `eT`, `T₀`, `R₀`, `u₀`, `v₀`, `data`, `δ`, `B₀`, the lower data
`E`, the sets \(\Lambda\), \(\sigma\) and these hypotheses, gives
`fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀`.

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: Lemma 3.8 (journal p. 14); (7.1) (journal p. 22); \(T_{0,M_Q}=T_0-T_{0,Q}\) (journal
p. 23); (7.8) (journal p. 24); (7.9), (7.12) and Theorem 7.1 (journal p. 25); Lemma 7.2 (journal
p. 26); (7.23) (journal p. 28); \(I_Q^w(T,\lambda)^Z\), \(J_Q(T,\lambda)^Z\), the induction
hypothesis for \(M_Q\) and \(K\)-finiteness (journal p. 29).
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
