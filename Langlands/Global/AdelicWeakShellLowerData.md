# A Levi-level model of a proper shell from lower exponential polynomials

In the proof of Lemma 7.2 (journal p. 26), Delorme treats the shell of a proper standard
parabolic \(Q\) by writing the integral \(I_Q^w(T,\lambda)^Z\) of the weak constant terms over
the shell as an integral over \(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of Levi pairings
\(\Omega^{T}_{P_0\cap M_Q}\) (by (7.23), journal p. 28). He replaces them by the regularized
pairings \(\omega^{T}_{P_0\cap M_Q}\) of the normalized restrictions to \(M_Q\), which gives
\(J_Q(T,\lambda)^Z\); the induction hypothesis for \(M_Q\) bounds the difference. He then writes
\(J_Q(T,\lambda)^Z\) as a sum over the standard parabolics \(P_1\subseteq Q\) of regularized
integrals of the exponential polynomials \(p_{P_1}\) (journal p. 29).

The module `Langlands.Global.AdelicWeakShellLeviModel` collects the hypotheses of this argument
on one shell in the predicate `HasWeakShellLeviModel`, which asks for a model \(\omega\) of the
inner Levi integrals. The present module takes for \(\omega\) the regularized pairing, on the
intrinsic standard family of the Levi factor \(M_J\), of lower exponential-polynomial data, as
Delorme does. It states and proves (`WeakShellLeviModelOfLowerDataStatement`, proved by
`weakShellLeviModel_of_lowerData`) that the predicate holds when the lower data satisfy the
hypotheses of the module `Langlands.Global.AdelicLeviModelIdentity` and the inner Levi integrals
are close to this regularized pairing. The integrability clauses and the model identity of the
predicate then come from `leviModelIdentity`. The module does not construct the lower data or
the ambient data from Eisenstein series, and it does not prove the uniform Levi bound or the
averaging hypothesis; both are hypotheses of the statement.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the generic cocharacter, the
relative roots and coroots, and the standard parabolics `P_I` with Levi factors `M_I`, indexed by
the standard indices `Idx` (sets of simple relative roots). `J` is a standard index, with Levi
factor `M = fam.M J`. The statement does not require `J` to be proper.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\). `dk`
  is the Haar probability measure `compactHaarProbability` of `K`.
- `C` is a choice of compact factors (compact sets \(\Omega_N\subseteq N_0(\mathbb A)\),
  \(\Omega_M\subseteq M_0(\mathbb A)^1\) and a compact subgroup of \(G(\mathbb A)\)); it enters
  only through the lifted shells. The statement does not assume the rational coverings (7.1) of
  `C`.
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\) for the same
  maximal split torus and cocharacter (module `Langlands.Global.AdelicIntrinsicStandardFamily`).
  `KM` is the inverse image of `K` under the adelic points of the composite \(M_J\to P_J\to G\)
  (`fam.l J ≫ fam.p J`). The statement is made for a fixed
  `hKM : IsIwasawaCompact ((low).p (low).bot) KM`: `KM` is compact and is an Iwasawa subgroup for
  the minimal standard parabolic of `low`.
- For `I ≤ J` (`hI`), \(L_I\) = `fam.intrinsicStandardIndex J I hI` is the standard index of `low`
  given by the same set of simple roots; every standard index of `low` is of this form for
  exactly one `I ≤ J`. `fam.intrinsicNestedLeviIso J I hI` is the isomorphism of the Levi factor
  of \(L_I\) in \(M_J\) with \(M_I\), over the ambient group, and `normOnePointsIso` is the
  induced isomorphism of the norm-one adelic points (module
  `Langlands.Global.AdelicNormOneQuotientIso`).
- `IsTruncationHaarWeight` (module `Langlands.Global.AdelicTruncationHaarWeight`): a function
  `vol` on the standard indices with `fam.IsTruncationHaarWeight hK vol` has `vol I > 0`, and the
  coordinate map `fam.relativeCorootGroupCoordinates I hK` carries `vol I` times the relative
  coroot product measure `fam.relativeCorootGroupMeasure I hK` to the Haar measure of the
  norm-one points \(G(\mathbb A)^1\). These weights stand where Delorme has the constants
  \(C_Q=\mathrm{vol}(\mathfrak a_Q^G/L_Q)\) (journal pp. 22 and 24).
- `T₀ : V fam.T` is the lower cutoff of the characteristic regions and `R₀` a real threshold.
  `fam.IsRegularTruncationParameter R₀ T` says that `T` lies in the real span of the relative
  coroots and \(\alpha(T)\ge R_0\) for every simple relative root \(\alpha\).
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates, used for the norm
  \(\lVert t\rVert\) of a cutoff `T = eT.symm t`. `fam.truncationSector eT δ` is the set of
  coordinate vectors `t` with `eT.symm t` in the real coroot span and
  \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for all simple relative roots.
- `Y` is the quotient \(P_J(F)\backslash G(\mathbb A)^1\) with its quotient Haar measure `dY`,
  and
  `ψ = fam.characteristicShellCoordinates J hK` maps radical, positive split, norm-one Levi and
  compact coordinates \(((r,(b,q)),k)\) to the class of the product \(r\,b\,q\,k\) in `Y`.
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ` (one coordinate for each simple
  relative root outside `J`) with Lebesgue measure, and `e = fam.relativeSplitCoordinatesEquiv J`
  identifies the positive split points of \(P_J\) with `X` through the projected simple coroots.
- For cutoffs `T`, `S`: `fam.presentedCharacteristicShellLift J hK C T₀ T S` is the lifted shell
  of `J` in `Y` between the cutoffs `T` and `T + S`; `fam.characteristicCorootSplitShell J T S`
  is the split shell in `X` (Delorme's \(\mathfrak a_Q^{G,++}(T+S,T)\) for \(Q=P_J\), in coroot
  coordinates); and `fam.characteristicLeviHeightRegion J hK T₀ T` is the characteristic region of
  the norm-one rational Levi quotient \(M(F)\backslash M(\mathbb A)^1\), both cutoffs projected
  to the Levi coroot space, with the quotient Haar measure `dM`.
- For `f : Y → ℂ`, `fam.normalizedCharacteristicShellLeviFunction J hK f b k` is the function on
  the Levi quotient whose value at the class of \(q\) is \(f(\psi((1,(b,q)),k))\) times the
  inverse square of the half-modulus of \(P_J\) at `b` (module
  `Langlands.Global.AdelicCharacteristicShellIntegral`). Write
  \[
  L_f(T;y,k)=\int_{\text{Levi region of }(T_0,T)}
    \text{normalizedCharacteristicShellLeviFunction}\ f\ (e^{-1}y)\ k\ q\ \,dM(q).
  \]
- `UnitaryPairingExpansion I` (module `Langlands.Global.AdelicTruncatedEisensteinPairing`) is a
  finite set of unitary exponents (`exponents`) with polynomial coefficients
  (`coefficient λ`) in coordinates indexed by the simple roots outside `I`; `eval` gives the
  exponential polynomial, and `IsRegular` says that every coroot value
  \(\langle\lambda,\check\alpha_I\rangle\) of a listed exponent is nonzero. For weights `volM` on the standard indices of `low` and lower
  data `e` on them, `(low).regularizedPairing volM e Tp` is the sum over the standard indices
  `L` of `low` of `volM L` times the regularized integral of `e L` over the negative coroot cone
  translated to the projection of `Tp` (Delorme's \(\omega^{T}_{P_0\cap M_J}\), (7.9), journal
  p. 25, for \(M_J\)).
- For ambient data `d` on `I ≤ J`, `d.relativeFaceIntegral hI T S` (module
  `Langlands.Global.AdelicRegularizedPairingIncrement`) is Delorme's regularized integral of
  \(p_{P_1}\) over \(\mathfrak a_Q^{G,++}(T+S,T)+\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\) for
  \(P_1=P_I\), \(Q=P_J\), without the constant \(C_{P_1}\); the page of
  `Langlands.Global.AdelicWeakShellLeviModel` describes it in full.
- `fam.nestedRelativeSplitAdd hI (y, c)` is the coordinate vector, at the level `I`, of the sum
  of the split vector of `y` for `J` in `G` and the split vector of `c` for \(L_I\) in \(M_J\)
  (module `Langlands.Global.AdelicNestedSplitHaarCoordinates`).

## The statement

`WeakShellLeviModelOfLowerDataStatement fam J hK C hKM` says: let

- `vol` be weights with `fam.IsTruncationHaarWeight hK vol` and `volM` weights with
  `(low).IsTruncationHaarWeight hKM volM`;
- `sc : Idx → ℝ≥0` be scales such that, for every `I ≤ J`,
  `normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)` carries the Haar measure of the norm-one
  points of the Levi factor of \(L_I\) in \(M_J\) to `sc I` times the Haar measure of the
  norm-one points of \(M_I\) (the theorem `intrinsicNestedLeviIsoHaar` of the module
  `Langlands.Global.AdelicNestedCorootIwasawaMeasure` gives a positive scale of this kind);
- `eT`, `T₀`, `R₀`, `δ` be as above and `B₀` a set of parameters `x : Fin n → ℝ`;
- `u₀ : (Fin n → ℝ) → Y → ℂ` and `v₀ : Y → ℂ` be functions on `Y`, and
  `data x I : fam.UnitaryPairingExpansion I` ambient data for every parameter `x` and every
  standard index `I`;
- `E x y k L : (low).UnitaryPairingExpansion L` be lower data for every parameter `x`, every
  split point `y : X`, every `k ∈ K` and every standard index `L` of `low`, with finite sets
  `Λ x L` of exponents and `σ x L` of monomial exponents;

and assume

1. *radical invariance*: \(u_{0,x}(\psi((r,(b,q)),k))=u_{0,x}(\psi((1,(b,q)),k))\) for every
   `x` and all \(r,b,q,k\), and likewise for `v₀`;
2. *regular ambient data*: `(data x I).IsRegular` for every \(x\in B_0\) and every `I ≤ J`;
3. *fixed shape of the lower data*: for every \(x\in B_0\) and all `y`, `k`, `L`,
   `(E x y k L).exponents = Λ x L`, `(E x y k L).IsRegular`, and for every `λ ∈ Λ x L` the
   monomials of the polynomial `(E x y k L).coefficient λ` lie in `σ x L`;
4. *integrable coefficients*: for every \(x\in B_0\), every `L`, every `λ ∈ Λ x L` and every
   `mo ∈ σ x L`, the coefficient of the monomial `mo` in `(E x y k L).coefficient λ` is
   integrable in `k` for `dk`, for every `y`, and is integrable in `(y, k)` on `Kx × K` for
   Lebesgue measure on `Kx` times `dk`, for every compact set `Kx ⊆ X`;
5. *averaging*: for every \(x\in B_0\), every `I ≤ J`, every `y : X` and every coordinate vector
   `c` on the simple roots in `J` outside `I`,
   \[
   \int_K (E\,x\,y\,k\,L_I)\text{.eval}(c)\,dk
     = \mathrm{sc}_I\cdot(\mathrm{data}\ x\ I)\text{.eval}
       \big(\mathrm{nestedRelativeSplitAdd}\ hI\ (y,c)\big);
   \]
6. *lifted-shell integrability*: for every \(x\in B_0\) and all `t`, `s` in
   `fam.truncationSector eT δ` with `T = eT.symm t` regular above \(R_0\) and
   \(\lVert s\rVert\le\lVert t\rVert\), the product \(u_{0,x}\,\overline{v_0}\) is integrable on
   `fam.presentedCharacteristicShellLift J hK C T₀ T (eT.symm s)` for `dY`;
7. *uniform Levi bound*: there are constants \(B_\omega\ge0\) and \(\varepsilon>0\) such that for
   every \(x\in B_0\), all `t`, `s` as in 6, every `y` in the split shell
   `fam.characteristicCorootSplitShell J T (eT.symm s)` and every \(k\in K\),
   \[
   \bigl\lvert L_{u_{0,x}\overline{v_0}}(T;y,k)
     -(\mathrm{low})\text{.regularizedPairing}\ \mathrm{volM}\ (E\,x\,y\,k)\ T\bigr\rvert
     \le B_\omega e^{-\varepsilon\lVert t\rVert}.
   \]

Then `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀` holds.

In Delorme's argument, `u₀ x` and `v₀` are the weak constant terms \(E(\lambda)^w_Q\) and
\(\Phi^w_Q\) along \(Q=P_J\) (journal p. 28). `E x y k L` plays the role of the exponential
polynomial of the pairing along \(R_1=L\) of the normalized restrictions
\([E(\lambda)^w_Q]_{M_Q,k}\), \([\Phi^w_Q]_{M_Q,k}\) to \(M_Q\), with the central translate by the
split vector of `y` acting on the whole pairing, and `data x I` that of the pairing of the weak
constant terms along \(P_1=P_I\). Hypothesis 7 is the clause through which the induction
hypothesis for \(M_Q\) (journal p. 29) enters; Delorme's bound for \(M_Q\) carries a polynomial
factor in the central variable of \(M_Q\), and hypothesis 7 is the uniform form of it on the
split shell, which this module assumes. Hypothesis 5 stands for Delorme's use of Lemma 3.8 (iv)
(journal p. 14) together with the integration over \(K\). The statement applies to arbitrary
functions and data; it has no central variable \(Z\).

## Proof

Take as the model of `HasWeakShellLeviModel` the function
\[
\omega(x,t,s,y,k)=(\mathrm{low})\text{.regularizedPairing}\ \mathrm{volM}\ (E\,x\,y\,k)\
  (\mathrm{eT}^{-1}t),
\]
which does not depend on `s`, with the constants \(B_\omega\), \(\varepsilon\) of hypothesis 7.
Item 1 of the predicate is hypothesis 1. Fix \(x\in B_0\) and `t`, `s` as in hypothesis 6. Since
`t` lies in `fam.truncationSector eT δ`, its first clause says that `eT.symm t` lies in the real
coroot span. Hence `leviModelIdentity` (module `Langlands.Global.AdelicLeviModelIdentity`)
applies to the weights `vol`, `volM`, the scales `sc`, the data `data x`, the lower data
`E x`, the sets `Λ x`, `σ x` (hypotheses 2–5 at `x`) and the cutoffs `Tp = eT.symm t`,
`S = eT.symm s`. Its three conclusions give the two integrability clauses and the model identity
of the predicate. The lifted-shell integrability is hypothesis 6, and the uniform Levi bound is
hypothesis 7.

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: Lemma 3.8 (journal p. 14); (7.1) (journal p. 22); (7.7)–(7.8) (journal p. 24); (7.9)
(journal p. 25); Lemma 7.2 (journal p. 26); (7.23) (journal p. 28); \(I_Q^w(T,\lambda)^Z\),
\(J_Q(T,\lambda)^Z\), the induction hypothesis for \(M_Q\) and the expression of \(J_Q\) as a sum
over \(P_1\subseteq Q\) (journal p. 29).
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
