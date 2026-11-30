# Weak shell remainder data from a Levi-level model

In the proof of Lemma 7.2 (journal p. 26), Delorme bounds the integral \(I_Q^w(T,\lambda)^Z\) of
the weak constant terms over the shell of a proper standard parabolic \(Q\) in two steps
(journal pp. 28–29). By (7.23) the shell is the sum of the split shell
\(\mathfrak a_Q^{G,++}(T+S,T)\) and the characteristic region of \(M_Q\), and \(I_Q^w\) becomes an
integral over \(\mathfrak a_Q^{G,++}(T+S,T)\times K\) of Levi pairings
\(\Omega^{T}_{P_0\cap M_Q}\). Replacing them by the regularized pairings
\(\omega^{T}_{P_0\cap M_Q}\) gives \(J_Q(T,\lambda)^Z\), and the induction hypothesis for \(M_Q\)
bounds \(I_Q^w - J_Q\) by a function of type (7.21). He then writes \(J_Q(T,\lambda)^Z\) as a sum
over the standard parabolics \(P_1\subseteq Q\) of integrals of the exponential polynomials
\(p_{P_1}\) over the regions \(\mathfrak a_Q^{G,++}(T+S,T)+\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\),
which (7.26) (journal p. 30) assembles into the regularized pairing.

The weak shell data `HasWeakShellRemainderData` of the module
`Langlands.Global.AdelicProperShellRemainderBounds` contain, as item 2, a bound of type (7.21)
for the weak shell integral minus the weighted relative face integrals. This module states the
hypotheses of Delorme's argument on one proper shell as a single predicate
`HasWeakShellLeviModel`: a Levi-level model \(\omega\) (in the source, the integrand of
\(J_Q\)) that approximates the inner Levi integrals uniformly with exponential decay in the
cutoff and whose integral, with the coroot Haar weight of the shell, equals the sum of the
weighted face integrals (in the source, the expression of \(J_Q\) as a sum over \(P_1\subseteq
Q\)). It states and proves that such a model, together with pointwise bounds of the type (7.17),
(7.18), gives the weak shell data (`WeakShellRemainderDataOfLeviModelStatement`, proved by
`weakShellRemainderData_of_leviModel`). The module does not construct the model for Eisenstein
series; the model is a hypothesis.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the generic cocharacter, the
relative roots and coroots, and the standard parabolics indexed by the standard indices `Idx`
(sets of simple relative roots). `J` is a standard index, with parabolic \(P_J\), Levi factor
`M = fam.M J` and unipotent radical \(N_J\). The statement does not require `J` to be proper.

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K = G(\mathbb A)\) for the minimal standard parabolic \(P_0\).
  `dk` is the Haar probability measure of `K`.
- `C` is a choice of compact factors (compact sets \(\Omega_N\subseteq N_0(\mathbb A)\),
  \(\Omega_M\subseteq M_0(\mathbb A)^1\) and a compact subgroup of \(G(\mathbb A)\)).
  `IsRationalCovering C` is Delorme's pair of rational coverings (7.1) (journal p. 22),
  \(N_0(\mathbb A)=N_0(F)\Omega_N\) and \(M_0(\mathbb A)^1=M_0(F)\Omega_M\).
- `KM` is the inverse image of `K` in \(M(\mathbb A)\) under the inclusion of the Levi factor.
  `IsMaximalCompactSubgroup F M KM` says that it is a maximal compact subgroup of
  \(M(\mathbb A)\).
- `vol : Idx → ℝ` are weights. `fam.IsTruncationHaarWeight hK vol` (module
  `Langlands.Global.AdelicTruncationHaarWeight`) says that for every standard index `I`,
  `vol I > 0` and the coordinate map `fam.relativeCorootGroupCoordinates I hK` carries
  `vol I` times the relative coroot product measure `fam.relativeCorootGroupMeasure I hK` to the
  Haar measure of \(G(\mathbb A)^1\).
- `T₀ : V fam.T` is the lower cutoff of the characteristic regions (Delorme's Siegel basepoint
  \(T_0\) of (7.1)) and `R₀` a real threshold. `fam.IsRegularTruncationParameter R₀ T` says that
  `T` lies in the real span of the relative coroots and \(\alpha(T)\ge R_0\) for every simple
  relative root \(\alpha\).
- `eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)` is a choice of real coordinates, used for the norm
  \(\lVert t\rVert\) of a cutoff `T = eT.symm t`. `fam.truncationSector eT δ` is the set of
  coordinate vectors `t` with `eT.symm t` in the coroot span and
  \(\alpha(\mathrm{eT}^{-1}t)\ge\delta\lVert t\rVert\) for all simple relative roots.
- `QG` is the norm-one rational quotient \(G(F)\backslash G(\mathbb A)^1\), and `Y` the quotient
  \(P_J(F)\backslash G(\mathbb A)^1\) with its quotient Haar measure `dY`.
- `ψ = fam.characteristicShellCoordinates J hK` maps radical, positive split, norm-one Levi and
  compact coordinates \(((r,(b,q)),k)\) to the class of the product \(r\,b\,q\,k\) in `Y`.
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ` (one coordinate for each simple
  relative root outside `J`) with Lebesgue measure, and `e = fam.relativeSplitCoordinatesEquiv J`
  identifies the positive split points of \(P_J\) with `X` through the projected simple coroots.
- For cutoffs `T`, `S`: `fam.presentedCharacteristicShellLift J hK C T₀ T S` is the lifted shell
  of `J` in `Y` between the cutoffs `T` and `T + S`;
  `fam.characteristicShellPoints J hK C T₀ T S` is the set of points of \(G(\mathbb A)^1\) built
  from the compact factors whose height lies in this shell;
  `fam.characteristicCorootSplitShell J T S` is the split shell in `X` (Delorme's
  \(\mathfrak a_Q^{G,++}(T+S,T)\) in coroot coordinates); and
  `fam.characteristicLeviHeightRegion J hK T₀ T` is the characteristic region of the norm-one
  rational Levi quotient \(M(F)\backslash M(\mathbb A)^1\), both cutoffs projected to the Levi
  coroot space, with the quotient Haar measure `dM` (modules
  `Langlands.Global.AdelicCharacteristicShellMeasure`,
  `Langlands.Global.AdelicCharacteristicShellCoordinates` and
  `Langlands.Global.AdelicCharacteristicCorootShellIntegral`).
- For `f : Y → ℂ`, `fam.normalizedCharacteristicShellLeviFunction J hK f b k` is the function
  on the Levi quotient whose value at the class of \(q\) is \(f(\psi((1,(b,q)),k))\) times the
  inverse square of the half-modulus of \(P_J\) at `b` (module
  `Langlands.Global.AdelicCharacteristicShellIntegral`); it is well defined because
  \(\psi((1,(b,\gamma q)),k)=\psi((1,(b,q)),k)\) for \(\gamma\in M(F)\). Write
  \[
  L_f(T;y,k)=\int_{\text{Levi region of }(T_0,T)}
    \text{normalizedCharacteristicShellLeviFunction}\ f\ (e^{-1}y)\ k\ q\ \,dM(q).
  \]
- The parameters are points `x : Fin n → ℝ`. `u : (Fin n → ℝ) → QG → ℂ` and `v : QG → ℂ` are
  functions on `QG`, `u₀ : (Fin n → ℝ) → Y → ℂ` and `v₀ : Y → ℂ` functions on `Y`, and for every
  standard index `I`, `data x I : fam.UnitaryPairingExpansion I` is unitary
  exponential-polynomial data. For `I ≤ J`, \(A^x_{I,J}(T,S)\) =
  `(data x I).relativeFaceIntegral hIJ T S` (module
  `Langlands.Global.AdelicRegularizedPairingIncrement`) is a sum over the exponents of
  `data x I` of integrals over the strict split shell of `J` between the cutoffs `T` and
  `T + S`, written in the coordinates of the simple roots outside `J` with Lebesgue measure.
  The integrand at a split point is the regularized integral (module
  `Langlands.Global.AdelicRegularizedFaceIntegral`) of the exponential polynomial of
  `data x I` along the translated negative face spanned by the coordinates of the simple roots
  in `J` outside `I`; the vertex of the face has the weight coordinates of \(\pi_I T + H -
  \pi_J T\), where \(H\) is the split vector of the point and \(\pi_I\), \(\pi_J\) are the
  projections onto \(\mathfrak a_{P_I}\) and \(\mathfrak a_{P_J}\) along the coroots of `I` and `J`
  (`levelProjection`). In Delorme's expression of
  \(J_Q(T,\lambda)\) as a sum over \(P_1\subseteq Q\) (journal p. 29) this is the term of
  \(P_1=P_I\), whose domain is the split region \(\mathfrak a_Q^{G,++}(T+S,T)\) plus the
  translated negative Levi cone \(\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\). For `I = J` the face
  has no directions, and only the integration over the split shell remains.
- `fam.minimalShellHalfModulus hK g` is the half-modulus \(\delta_{P_0}^{1/2}\) at the Iwasawa
  height of `g` for \(P_0\) and `K`; write \(w(g)\) for its norm. For \(g\in G(\mathbb A)^1\),
  \([g]\) is its class in `QG` and \([g]_J\) its class in `Y`.

## The Levi-level model

`HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀` holds when

1. `u₀ x` (for every `x`) and `v₀` are radical-invariant in the coordinates `ψ`:
   \(u_{0,x}(\psi((r,(b,q)),k))=u_{0,x}(\psi((1,(b,q)),k))\), and likewise for `v₀`, for all
   \(r,b,q,k\);
2. there are a function `ω : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → X → K → ℂ` and constants
   \(B_\omega\ge 0\), \(\varepsilon>0\) such that for every \(x\in B_0\) and all `t`, `s` in
   `fam.truncationSector eT δ` with `T = eT.symm t` regular above \(R_0\), `S = eT.symm s` and
   \(\lVert s\rVert\le\lVert t\rVert\), writing \(f_x=u_{0,x}\,\overline{v_0}\):
   - \(f_x\) is integrable on the lifted shell `fam.presentedCharacteristicShellLift J hK C T₀ T S`
     for `dY`;
   - for `dk`-almost every `k`, \(y\mapsto\omega_{x,t,s}(y,k)\) is integrable on the split shell
     `fam.characteristicCorootSplitShell J T S`, and
     \(k\mapsto\int_{\text{split shell}}\omega_{x,t,s}(y,k)\,dy\) is integrable for `dk`;
   - the uniform Levi bound
     \(\lvert L_{f_x}(T;y,k)-\omega_{x,t,s}(y,k)\rvert\le B_\omega e^{-\varepsilon\lVert t\rVert}\)
     holds for every `y` in the split shell and every \(k\in K\);
   - the model identity
     \[
     \operatorname{vol}(J)\int_K\int_{\text{split shell}}\omega_{x,t,s}(y,k)\,dy\,dk
       =\sum_{I\le J}\operatorname{vol}(I)\,A^x_{I,J}(T,S)
     \]
     holds, the sum being the finite sum over the indices \(I\le J\).

In Delorme's argument `u₀ x` and `v₀` are the weak constant terms \(E(\lambda)^{w}_Q\) and
\(\Phi^w_Q\) along \(Q=P_J\) (at \(Z=0\)), which are left \(N_Q(\mathbb A)\)-invariant (journal
p. 28), and \(\omega_{x,t,s}(y,k)\) is the regularized pairing
\(\omega^{T}_{P_0\cap M_Q}([E(\lambda)^w_Q]^{M_Q,k},[\Phi^w_Q]^{M_Q,k})^{H}\) of the two
normalized restrictions to \(M_Q\), at the Levi projection of the cutoff \(T\). The central
translate acts on the entire pairing (journal p. 29, where Delorme writes it \(X+Z\); here
\(Z=0\)): \(H\) is the split vector represented by `y`, and both restrictions are evaluated at
\(m\exp H\). This
matches the integrand of \(L_{f_x}\), in which \(u_{0,x}\) and \(v_0\) are evaluated at the
same point. The uniform Levi bound is the clause through which the
induction hypothesis for \(M_Q\) enters. Delorme's bound for \(M_Q\) carries a polynomial factor
in the central variable of \(M_Q\), so the uniform form on the split shell has to be derived
when the model is constructed; this module does not do that. The model identity corresponds to
the expression of \(J_Q(T,\lambda)\) as a sum over the standard parabolics \(P_1\subseteq Q\)
(journal p. 29), written with the Library's Haar weights. The definition applies to arbitrary
functions, models, data and weights; it has no central variable \(Z\).

## The statement

`WeakShellRemainderDataOfLeviModelStatement fam J hK C` says: assume

1. `IsRationalCovering C` and `IsMaximalCompactSubgroup F M KM`;
2. `fam.IsTruncationHaarWeight hK vol`;
3. \(\alpha(T_0)\le R_0\) for every simple relative root \(\alpha\);
4. \(\delta\ge 0\);
5. `u₀ x` is measurable for every `x`, and `v₀` is measurable;
6. item 1 of `HasWeakShellRemainderData` (the pointwise bounds of type (7.17), (7.18)): there are
   \(M>0\), \(\varepsilon_b>0\) and \(p\in\mathbb N\) such that for every \(x\in B_0\), all `t`,
   `s` as in the model, and every `g` in `fam.characteristicShellPoints J hK C T₀ T S`,
   \[
   \lvert u_x[g]\rvert,\ \lvert v[g]\rvert\le w(g)\,M(1+\lVert t\rVert)^p,\qquad
   \lvert u_x[g]-u_{0,x}[g]_J\rvert,\ \lvert v[g]-v_0[g]_J\rvert
     \le w(g)\,M e^{-\varepsilon_b\lVert t\rVert};
   \]
7. `fam.HasWeakShellLeviModel J hK C eT T₀ R₀ vol u₀ v₀ data δ B₀`.

Then `fam.HasWeakShellRemainderData hK C eT J T₀ R₀ vol u v data δ B₀` holds. That predicate
is existential; the proof takes as its witnesses the given functions `u₀`, `v₀`, the constants
\(M\), \(\varepsilon_b\), \(p\) of hypothesis 6 for item 1, and for item 2, the weak shell bound
\[
\Bigl\lVert\int_{\text{lifted shell}}u_{0,x}\,\overline{v_0}\,d\mathrm Y
  -\sum_{I\le J}\operatorname{vol}(I)\,A^x_{I,J}(T,S)\Bigr\rVert\le B\,e^{-(\varepsilon/2)\lVert t\rVert},
\]
for a constant \(B\ge 0\) and the rate \(\varepsilon/2\), where \(\varepsilon\) is the rate of
the model. Hypotheses 3 and 4 are used only to obtain the cutoff conditions of the comparison
step below: if `T` is regular above \(R_0\), then \(\alpha(T-T_0)\ge 0\) for every simple root,
and \(\alpha(S)\ge\delta\lVert s\rVert\ge 0\) for the roots \(\alpha\) in `J`.

## Proof

Take the model \(\omega\) with its constants \(B_\omega\), \(\varepsilon\). The theorem
`characteristicLeviShellComparison` (module
`Langlands.Global.AdelicCharacteristicLeviShellComparison`) gives a real \(c>0\) for which `c`
times `fam.relativeCorootGroupMeasure J hK` is carried by `fam.relativeCorootGroupCoordinates J hK`
to the Haar measure of \(G(\mathbb A)^1\), constants \(A>0\), \(V_0>0\), and the comparison
bound. Under hypothesis 1 and the cutoff conditions \(\alpha(T-T_0)\ge 0\) for all simple roots
and \(\alpha(S)\ge 0\) for \(\alpha\in J\), let \(f\) be measurable, integrable on the lifted
shell and radical-invariant, and let \(\omega\) have the two integrability properties of the
model and satisfy \(\lvert L_f(T;y,k)-\omega(y,k)\rvert\le D\) on the split shell for all `k`.
Then
\(\lvert\int_{\text{lifted shell}}f\,d\mathrm Y-c\int_K\int_{\text{split shell}}\omega\rvert\le
cV_0(A(1+\lVert\mathrm{eT}\,S\rVert))^rD\), where \(r\) is the number of simple relative roots
outside `J`.

*The scalar is the weight.* By hypothesis 2 the same coordinate map carries `vol J` times the
same measure to the same Haar measure. Choose a compact subset of \(G(\mathbb A)^1\) with
nonempty interior; its Haar measure is positive and finite. Evaluating both pushforward
identities on it gives \(c=\operatorname{vol}(J)\) (the private lemma
`smul_eq_of_measurePreserving`).

*Polynomial absorption.* For \(\varepsilon>0\) and \(r\in\mathbb N\) put
\(C_p=r!\,e^{\varepsilon/2}/(\varepsilon/2)^r\). From \(z^r/r!\le e^z\) at
\(z=\tfrac\varepsilon2(1+R)\) one gets
\((1+R)^re^{-\varepsilon R}\le C_pe^{-(\varepsilon/2)R}\) for every \(R\ge 0\) (the private lemma
`exists_one_add_pow_mul_exp_le`).

*The weak shell data.* Item 1 is hypothesis 6. Put \(B=cV_0A^rB_\omega C_p\) and take the rate
\(\varepsilon/2\). Fix \(x\), `t`, `s` as in item 2. The function \(f_x=u_{0,x}\overline{v_0}\)
is measurable (hypothesis 5) and radical-invariant (item 1 of the model). By hypotheses 3 and 4
the cutoffs `T₀`, `T`, `S` satisfy the conditions of the comparison. Apply the comparison with
\(f_x\), the model \(\omega_{x,t,s}\), and \(D=B_\omega e^{-\varepsilon\lVert t\rVert}\), using
the integrability clauses and the uniform Levi bound of the model; here
\(\lVert \mathrm{eT}\,S\rVert=\lVert s\rVert\). Since \(c=\operatorname{vol}(J)\), the model
identity replaces \(c\int_K\int\omega_{x,t,s}\) by \(\sum_{I\le J}\operatorname{vol}(I)A^x_{I,J}(T,S)\).
Finally \((1+\lVert s\rVert)^r\le(1+\lVert t\rVert)^r\) because \(\lVert s\rVert\le\lVert t\rVert\),
and the absorption bound at \(R=\lVert t\rVert\) gives
\[
cV_0(A(1+\lVert s\rVert))^rB_\omega e^{-\varepsilon\lVert t\rVert}
  \le cV_0A^rB_\omega C_p\,e^{-(\varepsilon/2)\lVert t\rVert}.
\]

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
§7: (7.1), journal p. 22; Lemma 7.2, p. 26; (7.17) and (7.18), p. 27; (7.21), (7.22) and (7.23),
p. 28; \(I_Q^w(T,\lambda)^Z\), \(J_Q(T,\lambda)^Z\) and the expression of \(J_Q\) as a sum over
\(P_1\subseteq Q\), p. 29; (7.25) and (7.26), p. 30.
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
