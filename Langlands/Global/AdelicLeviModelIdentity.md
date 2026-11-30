# The Levi model identity of a proper shell

In the proof of Lemma 7.2 (journal p. 26), Delorme writes, for a standard parabolic \(Q\), the
integrated Levi model
\[
J_Q(T,\lambda)^Z=\int_{\mathfrak a_Q^{G,++}(T+S,T)\times K}
  \sum_{R_1\in\mathcal P_{st}(M_Q)} r^{T}_{R_1}\big(([E(\lambda)^w_Q]_{M_Q,k})^w_{R_1},
  ([\Phi^w_Q]_{M_Q,k})^{w,X+Z}_{R_1}\big)\,dX\,dk
\]
and then, "using Lemma 3.8 (iv), the definition (7.9), for \(M_Q\) and \(R_1\), and integrating
over \(K\)", as the sum over the standard parabolics \(P_1\subseteq Q\) of the regularized
integrals of \(p_{P_1}\) over \(\mathfrak a_Q^{G,++}(T+S,T)+\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\)
(journal p. 29).

This module proves the Lean form of the second equality, for arbitrary exponential-polynomial
data (`LeviModelIdentityStatement`, proved by `leviModelIdentity`). The Levi regularized
pairing of lower data, integrated over \(K\) and over the split shell of a standard index `J`
and multiplied by the coroot Haar weight of `J`, is the sum over the standard indices `I ≤ J`
of the coroot Haar weights of `I` times the relative face integrals of ambient data on `I`. The
input is that the average over \(K\) of the lower data at the index of \(M_J\) given by `I`
is a fixed Haar scale times the ambient data on `I` at the nested split points. This
hypothesis stands for Delorme's use of Lemma 3.8 (iv) and of the integration over \(K\). The
module does not construct the lower data or the ambient data from Eisenstein series or test
functions, and it does not prove the averaging hypothesis.

## Data and notation

`F` is a number field, `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism, and `fam` a standard parabolic family of `G`. Its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the generic cocharacter, the
relative roots and coroots, and the standard parabolics `P_I` with Levi factors `M_I`, indexed
by the standard indices (sets of simple relative roots). `J` is a standard index.

- `K ⊆ G(𝔸)` is a subgroup with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is compact and
  \(P_0(\mathbb A)K=G(\mathbb A)\) for the minimal standard parabolic \(P_0\). `dk` is the Haar
  probability measure `compactHaarProbability` of `K`.
- `low = fam.intrinsicStandardFamily J` is the standard parabolic family of \(M_J\) for the same
  maximal split torus and cocharacter (module `Langlands.Global.AdelicIntrinsicStandardFamily`).
  `Kₗ` is the inverse image of `K` under the adelic points of the composite
  \(M_J\to P_J\to G\) (`fam.l J ≫ fam.p J`), and `hKₗ` says that `Kₗ` is compact and is an
  Iwasawa subgroup for the minimal standard parabolic of `low`.
- For `I ≤ J` (`hI`), `fam.intrinsicStandardIndex J I hI` is the standard index of `low` given
  by the same set of simple roots; write \(L_I\) for it. Every standard index of `low` is of
  this form for exactly one `I ≤ J`. Its relative simple roots are the simple roots in `J`
  outside `I`. `fam.intrinsicNestedLeviIso J I hI` is the isomorphism of the Levi factor of
  \(L_I\) in \(M_J\) with \(M_I\), over the ambient group, and `normOnePointsIso` is the induced
  isomorphism of the norm-one adelic points (module `Langlands.Global.AdelicNormOneQuotientIso`).
- `IsTruncationHaarWeight` (module `Langlands.Global.AdelicTruncationHaarWeight`): a function
  `vol` on the standard indices with `fam.IsTruncationHaarWeight hK vol` has `vol I > 0`, and
  the coordinate map `((n, (x, m)), k) ↦ n · a_I(x) · m · k` carries `vol I` times the product
  of the normalized Haar measure of the unipotent radical, Lebesgue measure on the coroot
  coordinates `x` with the inverse-modulus density, the Haar measure of the norm-one Levi points
  and `dk`, to the Haar measure of the norm-one points \(G(\mathbb A)^1\). In the regularized
  pairing these weights stand where Delorme has the constants
  \(C_Q=\mathrm{vol}(\mathfrak a_Q^G/L_Q)\) (journal pp. 22 and 24); the page of that module
  compares the two normalizations.
- `UnitaryPairingExpansion I` (module `Langlands.Global.AdelicTruncatedEisensteinPairing`) is a
  finite set of unitary exponents \(\lambda\) (`exponents`) with polynomial coefficients
  \(P_\lambda\) (`coefficient λ`) in coordinates indexed by the simple roots outside `I`; `eval`
  gives the function
  \(c\mapsto\sum_\lambda e^{\sum_\alpha c_\alpha\langle\lambda,\check\alpha_I\rangle}P_\lambda(c)\),
  and `IsRegular` says that every value \(\langle\lambda,\check\alpha_I\rangle\) of a listed
  exponent is nonzero. `regularizedConeIntegral Tp` is the regularized integral of the data over
  the negative coroot cone translated to the projection of `Tp` (Delorme's \(r^{T}_I\) of (7.9),
  journal p. 25, without the constant \(C_I\)), and for weights `volM` on the standard indices
  of `low`, `(low).regularizedPairing volM e Tp` is the finite sum over the standard indices
  `L` of `low` of `volM L` times the regularized cone integral of `e L`: the Lean form of
  Delorme's \(\omega^{T}_{P_0\cap M_J}=\sum_{R_1}r^{T}_{R_1}\) for \(M_J\).
- For `y : fam.relativeSimpleRoots J → ℝ` (one coordinate for each simple root outside `J`) and
  `c` (one coordinate for each simple root in `J` outside `I`),
  `fam.nestedRelativeSplitAdd hI (y, c)` is the coordinate vector, at the level `I`, of the sum
  of the split vector of `y` for `J` in `G` and the split vector of `c` for \(L_I\) in \(M_J\)
  (module `Langlands.Global.AdelicNestedSplitHaarCoordinates`).
- `fam.characteristicCorootSplitShell J Tp S` is the split shell of `J` between the cutoffs `Tp`
  and `Tp + S` in the coordinates `y` (module
  `Langlands.Global.AdelicCharacteristicCorootShellIntegral`), Delorme's
  \(\mathfrak a_Q^{G,++}(T+S,T)\) for \(Q=P_J\); it carries Lebesgue measure. It is not compact
  in general; it agrees almost everywhere with a compact closed cell when `Tp` lies in the real
  coroot span (`relativeSplitBaseChart`).
- For ambient data `d` on `I ≤ J`, `d.relativeFaceIntegral hI Tp S` (module
  `Langlands.Global.AdelicRegularizedPairingIncrement`) is a sum over the exponents of `d` of
  integrals over the strict split shell of `J`, in the coordinates of the simple roots outside
  `J` with Lebesgue measure, of the regularized integrals of the exponential polynomial of `d`
  along the negative face
  spanned by the coordinates of the simple roots in `J` outside `I`, translated to the vertex
  with the coordinates at the level `I` of \(\pi_I T_p + H - \pi_J T_p\), where \(H\) is the
  split vector of the point. It is Delorme's regularized integral of \(p_{P_1}\) over
  \(\mathfrak a_Q^{G,++}(T+S,T)+\mathfrak a^{M_Q}_{P_1\cap M_Q,-}(T)\) for \(P_1=P_I\),
  \(Q=P_J\), without the constant \(C_{P_1}\).

## The statement

`LeviModelIdentityStatement fam J hK hKₗ` says: for

- weights `vol` with `fam.IsTruncationHaarWeight hK vol` and `volM` with
  `(low).IsTruncationHaarWeight hKₗ volM`;
- scales `s : StandardIndex → ℝ≥0` such that, for every `I ≤ J`,
  `normOnePointsIso (fam.intrinsicNestedLeviIso J I hI)` carries the Haar measure of the
  norm-one points of the Levi factor of \(L_I\) in \(M_J\) to `s I` times the Haar measure of the
  norm-one points of \(M_I\) (the theorem `intrinsicNestedLeviIsoHaar` of the module
  `Langlands.Global.AdelicNestedCorootIwasawaMeasure` gives a positive scale of this kind);
- ambient data `data I : fam.UnitaryPairingExpansion I` for every standard index `I`, with
  `(data I).IsRegular` for every `I ≤ J`;
- lower data `E y k L : (low).UnitaryPairingExpansion L` for every split point `y` of `J`, every
  `k ∈ K` and every standard index `L` of `low`, finite sets `Λ L` of exponents and finite sets
  `σ L` of monomial exponents, such that for all `y`, `k`, `L`:
  `(E y k L).exponents = Λ L`, `(E y k L).IsRegular`, and for every `λ ∈ Λ L` the monomials of
  the polynomial `(E y k L).coefficient λ` lie in `σ L`;
- integrability of the coefficients: for every `L`, `λ ∈ Λ L` and `m ∈ σ L`, the coefficient of
  the monomial `m` in `(E y k L).coefficient λ` is integrable in `k` for `dk`, for every `y`,
  and is integrable in `(y, k)` on `Kx × K` for Lebesgue measure on `Kx` times `dk`, for every
  compact set `Kx` of split points;
- the averaging hypothesis: for every `I ≤ J`, every split point `y` and every `c`,
  \[
  \int_K (E\,y\,k\,L_I)\text{.eval}(c)\,dk
    = s_I\cdot(\mathrm{data}\ I)\text{.eval}\big(\mathrm{nestedRelativeSplitAdd}\ hI\ (y,c)\big);
  \]
- and cutoffs `Tp S : V fam.T` with `Tp` in the real coroot span,

the following hold, with \(\Omega\) the split shell `fam.characteristicCorootSplitShell J Tp S`
and \(\omega(y,k)\) = `(low).regularizedPairing volM (E y k) Tp`:

1. for `dk`-almost every `k`, \(y\mapsto\omega(y,k)\) is integrable on \(\Omega\);
2. \(k\mapsto\int_\Omega\omega(y,k)\,dy\) is integrable for `dk`;
3. \[
   \mathrm{vol}\,J\cdot\int_K\int_\Omega\omega(y,k)\,dy\,dk
     =\sum_{I\le J}\mathrm{vol}\,I\cdot(\mathrm{data}\ I)\text{.relativeFaceIntegral}\ hI\ T_p\ S
   \]
   (a `finsum` over the standard indices `I ≤ J`).

In Delorme's argument, `data I` plays the role of the exponential polynomial \(p_{P_1}\) of the
pairing of the weak constant terms along \(P_1=P_I\), and `E y k L_I` that of the exponential
polynomial of the pairing along \(R_1=P_1\cap M_Q\) of the Levi restrictions at `k`, with the
central translate by the split vector of `y` acting on the whole pairing. The averaging
hypothesis is the step where Delorme combines Lemma 3.8 (iv) (journal p. 14), the transitivity
\((\varphi^w_Q)_{M_Q,k}=[((\varphi^w_P)_{M_P,k})^w_{Q\cap M_P}]_{M_Q,1}\) of weak constant terms,
with the integration over \(K\). The scale \(s_I\) and the Haar weights make explicit the
normalizations of measures that Delorme fixes in (2.2) (journal p. 7) and (7.7)–(7.8)
(journal p. 24); the statement has no central variable \(Z\).

## Proof

The implemented proof has four steps.

**Fubini.** The standard indices form a finite type. The split shell agrees almost everywhere
with a compact closed cell (`relativeSplitBaseChart`), so Lebesgue measure restricted to the
shell equals Lebesgue measure restricted to the cell. For fixed `L`, every lower data
`E y k L` has the exponents `Λ L` and monomials in `σ L`, so its regularized cone integral is the
finite sum, over pairs `(λ, m) ∈ Λ L × σ L`, of the coefficient of `m` in
`(E y k L).coefficient λ` times the regularized cone integral of the data with the single
exponent `λ` and the coefficient `X^m` (`regularizedConeIntegral_eq_sum`, module
`Langlands.Global.AdelicRegularizedPairingFiniteLinearity`; the auxiliary data are regular
because `E 0 1 L` is). With the integrability hypothesis on the compact cell, the lower cone
integrals, and hence the finite weighted sum \(\omega\), are integrable on the product of the
shell and `K`. Fubini's theorem gives conclusions 1 and 2 and lets the integrals be exchanged:
the left side of 3 is `vol J` times the integral over the shell of \(\int_K\omega(y,k)\,dk\).

**Average over `K`.** For fixed `y` and `L`, the data with exponents `Λ L` and, for each
exponent `λ`, the polynomial whose coefficient of each `m ∈ σ L` is the `dk`-average of the
coefficient of `m` in `(E y k L).coefficient λ`, is regular. Its values are the `dk`-averages of
the values of `E y k L`, and by the same finite linearity its regularized cone integral is the
`dk`-average of those of `E y k L`. Hence \(\int_K\omega(y,k)\,dk\) is the sum over `L` of
`volM L` times the regularized cone integral of the averaged data, and the sum over `L` is
reindexed by the bijection `I ↦ L_I` from the standard indices `I ≤ J`.

**One index `I ≤ J`.** `nestedCorootIwasawaMeasure` (module
`Langlands.Global.AdelicNestedCorootIwasawaMeasure`), applied to the weights of `vol` at `I` and
`J`, of `volM` at \(L_I\) and to the scale `s I`, gives
`vol I = vol J · volM L_I · s I`; as `vol I > 0`, `s I ≠ 0`. By the averaging hypothesis, the
averaged data at \(L_I\) multiplied by \((s_I)^{-1}\) (`UnitaryPairingExpansion.scale`) has at
every `(y, c)` the value of `data I` at the nested split point. `leviFaceIntegral` (module
`Langlands.Global.AdelicLeviFaceIntegral`) then shows that its regularized cone integral is
integrable on the shell with integral the relative face integral of `data I`. Multiplying by
`s I` (`regularizedConeIntegral_scale`) gives that `vol J · volM L_I` times the integral over the
shell of the regularized cone integral of the averaged data is `vol I` times the relative face
integral of `data I`.

**Assembly.** Exchanging the finite sum over `I ≤ J` with the integral over the shell and
summing the identities of the previous step gives conclusion 3.

Source. P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023),
109107: (2.2) (journal p. 7); Lemma 3.8 (journal p. 14); (7.7)–(7.8) (journal p. 24); (7.9)
(journal p. 25); Lemma 7.2 (journal p. 26); the expressions of \(J_Q(T,\lambda)^Z\) (journal
p. 29).
