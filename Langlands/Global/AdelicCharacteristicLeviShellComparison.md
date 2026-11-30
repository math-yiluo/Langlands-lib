# Comparing a characteristic shell integral with a Levi-level model

In the proof of Lemma 7.2, Delorme writes the integral of the weak constant terms over the shell
of a proper standard parabolic \(Q\) as an integral over \(K\) and the split shell
\(\mathfrak a_Q^{G,++}(T+S,T)\) of Levi integrals over the characteristic region of \(M_Q\)
(his (7.23) and the display that follows it, journal pp. 28–29). Each Levi integral is the
characteristic pairing \(\Omega^{T}_{P_0\cap M_Q}\) at the lower shell cutoff \(T\). He then
replaces it by the regularized pairing \(\omega^{T}_{P_0\cap M_Q}\) at the same cutoff, using the
induction hypothesis for \(M_Q\), and states that the difference, integrated over the split shell
and \(K\), is bounded by a function of type (7.21). In the Lean statements the lower shell cutoff
\(T\) is `Tp`; the truncation on \(M_Q\) uses the projection of `Tp` to the Levi coroot space,
and `T₀` is the fixed Siegel basepoint \(T_0\) of (7.1), journal p. 22. This module proves the
integration step of that argument in the Library's coordinates. The pointwise Levi-level bound is
a hypothesis; the module does not prove it.

The module contains two statements, both proved:

- `CharacteristicCorootShellIntegrableStatement` (proved by `characteristicCorootShellIntegrable`):
  the inner Levi integrals are integrable on the split shell and over the compact;
- `CharacteristicLeviShellComparisonStatement` (proved by `characteristicLeviShellComparison`):
  the comparison bound itself.

## Data and notation

`F` is a number field and `G` an affine group scheme over `Spec F`, locally of finite type, with
affine structure morphism. `fam` is a standard parabolic family of `G`; its fields give the
connected reductivity of `G`, the maximal split torus `fam.T`, the relative roots and coroots
and the standard parabolics indexed by the standard indices (sets of simple relative roots).
`J` is a standard index, with parabolic \(P_J\), Levi factor `M = fam.M J`, unipotent radical
\(N_J\) and split component \(A_J\).

- `K` is a subgroup of \(G(\mathbb A)\) with `hK : IsIwasawaCompact (fam.p fam.bot) K`: `K` is
  compact and \(P_0(\mathbb A)K = G(\mathbb A)\) for the minimal standard parabolic \(P_0\).
  `dk` is the Haar probability measure of `K`.
- `C` is a choice of compact factors (compact sets \(\Omega_N\subseteq N_0(\mathbb A)\),
  \(\Omega_M\subseteq M_0(\mathbb A)^1\) and a compact subgroup of \(G(\mathbb A)\)). It enters
  through the lifted shell below and through the second hypothesis of both statements, Delorme's
  rational coverings (7.1), \(N_0(\mathbb A)=N_0(F)\Omega_N\) and
  \(M_0(\mathbb A)^1=M_0(F)\Omega_M\) (`IsRationalCovering C`).
- `KM` is the inverse image of `K` in \(M(\mathbb A)\) under the inclusion of the Levi factor.
  The first hypothesis of both statements, `IsMaximalCompactSubgroup F M KM`, says that it is a
  maximal compact subgroup of \(M(\mathbb A)\).
- `X` is the coordinate space `fam.relativeSimpleRoots J → ℝ`, one real coordinate for each
  simple relative root outside `J`, with Lebesgue measure. `e = fam.relativeSplitCoordinatesEquiv J`
  identifies the positive split points of \(A_J\) with `X` through the projected simple coroots
  (module `Langlands.Global.AdelicNestedSplitHaarCoordinates`).
- `Q` is the quotient \(P_J(F)\backslash G(\mathbb A)^1\) with its quotient Haar measure `dQ`,
  and `ψ = fam.characteristicShellCoordinates J hK` the map from radical, positive split, norm-one
  Levi and compact coordinates \(((n,(b,m)),k)\) to `Q` taking them to the class of the product
  \(n\,b\,m\,k\).
- For cutoffs `T₀`, `Tp`, `S` in the cocharacter space `V fam.T`:
  `fam.presentedCharacteristicShellLift J hK C T₀ Tp S` is the lifted characteristic shell of
  `J` in `Q` (module `Langlands.Global.AdelicCharacteristicShellMeasure`);
  `fam.characteristicCorootSplitShell J Tp S` is the split shell in coroot coordinates, the
  points of `X` whose split vector \(Y\) lies in the relative coroot span with
  \(\alpha(Y-\pi\,\mathrm{Tp})>0\) and \(\varpi_\alpha(Y-\pi(\mathrm{Tp}+S))\le 0\) for the simple
  roots \(\alpha\) outside `J` (\(\pi\) the projection onto the split part, \(\varpi_\alpha\) the
  fundamental weights); it corresponds to Delorme's \(\mathfrak a_Q^{G,++}(T+S,T)\);
  `fam.characteristicLeviHeightRegion J hK T₀ Tp` is the characteristic region of the norm-one
  rational Levi quotient \(M(F)\backslash M(\mathbb A)^1\), with both cutoffs projected onto the
  Levi coroot space (module `Langlands.Global.AdelicCharacteristicShellCoordinates`), with the
  quotient Haar measure `dM`.
- `fam.normalizedCharacteristicShellLeviFunction J hK f b k m` is the value of `f` at
  \(b\,m\,k\) multiplied by the inverse square of the half-modulus of \(P_J\) at `b` (module
  `Langlands.Global.AdelicCharacteristicShellIntegral`). This is Delorme's normalization
  \(e^{-2\rho_Q(X)}\) of the shell integral, written as a function of the Levi quotient.
- `eT : V fam.T ≃ₗ[ℝ] (Fin d → ℝ)` is any choice of real coordinates, used for the norm
  \(\lVert S\rVert\) of an increment.

For a function `f` on `Q`, a split coordinate `x` and a compact point `k`, write
\[
L_f(x,k) = \int_{\text{Levi region of }(T_0,\mathrm{Tp})}
  \text{normalizedCharacteristicShellLeviFunction}\ f\ (e^{-1}x)\ k\ m\ \,dM(m).
\]

## The integrability statement

`CharacteristicCorootShellIntegrableStatement fam J hK C` says: assume `KM` is maximal compact in
\(M(\mathbb A)\) and `IsRationalCovering C`. Let `T₀`, `Tp`, `S` satisfy
\(\alpha(\mathrm{Tp}-T_0)\ge 0\) for every simple relative root \(\alpha\) and \(\alpha(S)\ge 0\)
for every \(\alpha\in J\). Let `f : Q → ℂ` be measurable and integrable on the lifted shell, and
radical-invariant in the coordinates `ψ`: \(f(\psi((n,(b,m)),k)) = f(\psi((1,(b,m)),k))\) for all
\(n, b, m, k\). Then for `dk`-almost every `k` the function \(x\mapsto L_f(x,k)\) is integrable on
the split shell `fam.characteristicCorootSplitShell J Tp S`, and
\(k\mapsto\int_{\text{split shell}}L_f(x,k)\,dx\) is integrable for `dk`.

## The comparison statement

`CharacteristicLeviShellComparisonStatement fam J hK C eT` says that there is a real number
\(c>0\) with the following three properties.

1. The relative coroot product measure `fam.relativeCorootGroupMeasure J hK`, multiplied by
   \(c\), is carried to the chosen Haar measure of \(G(\mathbb A)^1\) by the coordinate map
   `fam.relativeCorootGroupCoordinates J hK` (module
   `Langlands.Global.AdelicRelativeCorootIwasawaMeasure`). This clause fixes \(c\): it is the
   scalar of `characteristicCorootShellIntegral`.
2. There are \(A>0\) and \(V_0>0\) such that, for all `Tp`, `S`, the split shell has finite
   Lebesgue measure at most \(V_0\,(A(1+\lVert \mathrm{eT}\,S\rVert))^r\), where \(r\) is the
   number of simple relative roots outside `J`.
3. Assume `KM` is maximal compact in \(M(\mathbb A)\) and `IsRationalCovering C`. Let `T₀`, `Tp`,
   `S` and `f` be as in the integrability statement. Let \(\omega : X\times K\to\mathbb C\) and
   \(D\ge 0\) satisfy: for `dk`-almost every `k`, \(x\mapsto\omega(x,k)\) is integrable on the
   split shell; \(k\mapsto\int_{\text{split shell}}\omega(x,k)\,dx\) is integrable for `dk`; and
   \(\lvert L_f(x,k)-\omega(x,k)\rvert\le D\) for every `x` in the split shell and every
   \(k\in K\). Then
   \[
   \Bigl\lvert \int_{\text{lifted shell}} f\,dQ \;-\; c\int_K\int_{\text{split shell}}
     \omega(x,k)\,dx\,dk \Bigr\rvert \le c\,V_0\,(A(1+\lVert\mathrm{eT}\,S\rVert))^r\,D .
   \]

In Delorme's argument (journal p. 29) \(f\) is the weak constant term along \(Q\) of the
Eisenstein series times the complex conjugate of the weak constant term of the test function,
both evaluated at the prescribed central shift \(Z\):
\(f = E(\lambda)^{w,Z}_Q\,\overline{\Phi^{w,Z}_Q}\). Then \(\omega(x,k)\) is the regularized
pairing \(\omega^{T}_{P_0\cap M_Q}([E(\lambda)^w_Q]^{M_Q,k},[\Phi^w_Q]^{M_Q,k})^{H+Z}\), at the
Levi projection of the lower cutoff \(T=\)`Tp`, of the two normalized restrictions to \(M_Q\).
The central translate acts on the entire pairing (Delorme writes it \(X+Z\)); here \(H\) is the
split vector represented by the point `x` of the split shell, and both restrictions are
evaluated at \(m\exp(H+Z)\), in agreement with \(f\), whose two factors are evaluated at the
same point. The bound \(D\) is supplied by the induction hypothesis for \(M_Q\). Here \(f\) and
\(\omega\) are arbitrary. The statement has no central variable \(Z\), and it is stated for the given
cutoffs only. The exponential decay in the cutoff is not part of it, and neither is the
comparability condition \(\lVert S\rVert\le k_0\lVert T\rVert\) of Lemma 7.2 (journal p. 26), for
a fixed \(k_0>0\).

## Proofs

**Integrability.** Choose the Haar measure on the positive split points and the scalar of
`relativeCorootIwasawaMeasure`, for which the quotient formula holds with the radical quotient of
volume one. Pull `f` back along the shell coordinates: by the shell measure theorem
`characteristicRelativeProductMeasure_preserving_lift_of_measure` it is integrable for the
restricted product measure. For almost every compact point the slice is integrable (Fubini). On
one slice the radical coordinate is integrated out (the integrand does not depend on it and the
radical domain has measure one), and the norm-one Levi variable is pushed to the Levi quotient
region. The split density is the reciprocal of the squared half-modulus of \(P_J\) at `b`. The
unnormalized Levi integral \(\int f(b\,m\,k)\,dM(m)\) equals the squared half-modulus at `b`
times the normalized Levi integral (the inner integral defining `L_f`), and the square extracted
in this way cancels the density
(`relativePositiveDensity_toReal`, `integral_relativePositiveDensity_cancel`). This gives
integrability of the inner Levi integrals on the split height region and identifies the slice
integral. The integral over the compact of the slice integrals is integrable by Fubini. Finally
the coroot chart `e` carries a positive multiple of Lebesgue measure on the split shell in `X`
to the split Haar measure on the split height region
(`relativeSplitCoordinatesEquiv_symm_preimage_shell`), which transports both statements to the
coordinates `X`.

**Comparison.** Take \(c\) and the shell identity from `characteristicCorootShellIntegral`:
the shell integral of `f` equals \(c\int_K\int_{\text{split shell}}L_f(x,k)\,dx\,dk\). Take the
split Haar measure \(da\) and the chart scalar \(c'\) from `relativeCorootIwasawaMeasure`, and
\(A\) and the constant \(c_1\) of the bound \(da(\text{split height region})\le
c_1(A(1+\lVert\mathrm{eT}\,S\rVert))^r\) from `characteristicSplitVolume`. Since the chart
carries \(c'\) times Lebesgue measure to \(da\), the split shell has Lebesgue measure
\(da(\text{split height region})/c'\), which gives item 2 with \(V_0=c_1/c'\). For item 3 the
integrability statement and the hypotheses on \(\omega\) allow the difference to be written as
\(c\int_K\int_{\text{split shell}}(L_f-\omega)\,dx\,dk\). For each `k` the inner integral has
absolute value at most \(D\) times the measure of the split shell, hence at most
\(D\,V_0(A(1+\lVert\mathrm{eT}\,S\rVert))^r\). Since `dk` is a probability measure, the same
bound holds after integrating over `K`.

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107,
§7: (7.1), journal p. 22; (7.7), p. 24; Lemma 7.2, p. 26; (7.21) and (7.23), p. 28; the
expression of \(I_Q^w(T,\lambda)\) as an integral over
\(\mathfrak a_Q^{G,++}(T+S,T)\times K\) and its comparison with \(J_Q(T,\lambda)\), pp. 28–29.
[Published article](https://doi.org/10.1016/j.aim.2023.109107)
