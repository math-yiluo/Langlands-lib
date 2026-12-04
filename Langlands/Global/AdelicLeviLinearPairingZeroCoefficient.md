# The zero exponent of the compact-averaged one-factor pairing

The module `Langlands.Global.AdelicLeviLinearPairingZeroCoefficient` shows that the
compact average of the one-factor truncated pairing on a Levi quotient is, as a
function of the truncation parameter, a polynomial exponential without zero exponent
plus the value at zero of a meromorphic continuation of the twisted norm-one Levi
integrals.

Throughout, \(G\) is a connected reductive group over a number field \(F\) with a
maximal split torus \(T\), \(\nu\) is a generic cocharacter, \(D\) is relative root
reflection data, \(K\) is a compact subgroup of \(G(\mathbb A)\) in good position for
the minimal parabolic (`IsIwasawaCompact`), and the real-linear restriction
\(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\) is bijective. The standard
parabolics come from `StandardParabolicFamily.ofMaximalSplitTorus`. For a set \(P\) of
simple roots, \(Q_P\) is the standard parabolic, \(M_P\) its Levi,
\(\iota_P : M_P(\mathbb A)\to G(\mathbb A)\) the Levi inclusion and
\(M_P(\mathbb A)^1\) the norm-one subgroup. For \(R \subseteq P\), \(\Gamma_R^1\) is
`parabolicRationalNormOneSubgroup` of the intrinsic lower parabolic of \(M_P\) indexed
by \(R\), and \(\mu_R\) is the Haar quotient measure on
\(\Gamma_R^1\backslash M_P(\mathbb A)^1\). The compact Haar probability on \(K\) is
written \(dk\), and \(K_\infty\) is the inverse image of \(K\) in
\(G(F_\infty)\).

## Definitions

`lowerLeviFinsetIndex_le`. For \(R\) in the powerset of \(P\), the index of \(Q_R\) lies
below that of \(Q_P\).

`relativeLeviLinearPairingAverage P T₂ φ ψ` is
\[
  \int_K \int_{M_P(F)\backslash M_P(\mathbb A)^1}
    \Lambda^{T_2,P}\varphi(\iota_P(m)k)\,\overline{\psi(\iota_P(m)k)}\,dm\,dk ,
\]
the compact average of `relativeLeviRightTranslatedLinearPairing` at the identity
translate. Here \(\Lambda^{T_2,P}\) is Arthur's relative truncation `relativeTruncation`
and \(dm\) is `normOneRationalQuotientHaarMeasure`.

`normOneLeviTwistedTerm R Tp φ ψ ω` is the function
\((k,q)\mapsto\) `leviPairingKernel` \(R\), \(P\), \(T\), \(\omega\), \(\varphi\),
\(\psi\) at \(\iota_P(m_q)\) and \(k\) on \(K\times\Gamma_R^1\backslash M_P(\mathbb A)^1\),
where \(m_q\) is the chosen representative of \(q\). Its value is
\[
  \Lambda^{T,R}\varphi(\iota_P(m_q)k)\,\overline{\Lambda^{T,R}\psi(\iota_P(m_q)k)}\,
  e^{\omega(H_R(\iota_P m_q)-H_P(\iota_P m_q))}\,\tau_R^P(H_0(\iota_P m_q)-T).
\]

## Statements

`integrable_relativeLeviLinearPairing_compact`. Let \(P\) consist of simple roots, let
\(K\) be maximal compact, let \(\rho\) be a matrix representation of \(G\) and let \(G\)
be smooth of some relative dimension. Let \(\varphi,\psi\) satisfy
`IsAutomorphicOn` for \(Q_P\), \(K_\infty\) and \(\rho\). Fix \(T\) and \(X\). Assume that
for every \(R \subseteq P\), every \(Y\) and every \(k \in K\) the kernel
`relativeLeviGammaTranslateKernel` \(R\), \(P\), \(T\), \(\varphi\), \(\psi\), \(k\), \(1\),
\(Y\) is \(\mu_R\)-integrable. By `relativeLeviGammaTranslateKernel_one` this kernel is
\(m\mapsto\Lambda^{T,R}\varphi(\iota_P(m)k)\,\Gamma_R'^P(H_0(\iota_P(m)k)-T,Y)\,
\overline{\psi(\iota_P(m)k)}\). Then
\(k\mapsto\) `relativeLeviRightTranslatedLinearPairing` \(P\), \(T+X\), \(\varphi\),
\(\psi\), \(k\), \(1\) is \(dk\)-integrable.

`exists_relativeLeviLinearPairingAverage_zeroCoefficient`. Let \(P\), \(K\), \(\rho\) and
the smoothness be as above, and assume moreover that \(\rho\) is a closed embedding
(`IsClosedSubgroup`). Then there is \(c_0\in\mathbb R\) with the following property. Let
\(\varphi,\psi\) be automorphic on \(Q_P\) as above, and let \(T\) satisfy
\(\alpha(T)>c_0\) for every simple root \(\alpha\). For each \(R\subseteq P\) let
\(\lambda_{R,j}\) (\(j<k_R\)) and \(\lambda'_{R,j}\) (\(j<k'_R\)) be complex character
parameters of \(P_R\) and let \(f_{R,j}\), \(f'_{R,j}\) be functions with
`HasPolynomialOrbit` for \(Q_R\), the respective label and a common degree \(n\), such that
\[
  \varphi_{Q_R}=\sum_j f_{R,j}, \qquad \psi_{Q_R}=\sum_j f'_{R,j}
\]
for the constant terms `constantTerm`. Assume that each label pair satisfies
`HasRegularRelativePairLabels` relative to \(P\): for all \(j,j'\), every
\(\alpha\in P\setminus R\) and the vector \(H\) with \(\beta(H)=0\) for \(\beta\in R\),
\(\beta(H)=\delta_{\alpha\beta}\) for \(\beta\in P\setminus R\) and zero projection to
\(\mathfrak a_P\), the exponent `relativeTruncatedInnerProductExponent` of
\((\lambda_{R,j},\lambda'_{R,j'})\) does not vanish at \(H\). Assume finally that the
kernels of the previous statement are \(\mu_R\)-integrable for every \(R\), \(X\) and
\(k\). Then there are a function \(C\) on \(\operatorname{Hom}_{\mathbb R}(\mathfrak a_0,\mathbb C)\), a set
\(U\) and \(B\in\mathbb R\) such that

1. \(C\) is meromorphic in coordinates on \(U\) (`IsMeromorphicInCoordinatesOn`) and
   \(0\in U\);
2. for every \(\omega\) with \(\operatorname{Re}\omega(\alpha^\vee)<-B\) for all simple
   \(\alpha\) (`negativeCorootParameters`) for which every `normOneLeviTwistedTerm`
   \(R\) is integrable for \(dk\otimes\mu_R\),
   \[
     C(\omega)=\sum_{R\subseteq P}\int_{K\times\Gamma_R^1\backslash M_P(\mathbb A)^1}
       \text{normOneLeviTwistedTerm}_R(\omega);
   \]
3. there are a finite set \(S\) with \(0\notin S\) and \(b\in\mathbb N\) such that
   \(X\mapsto\) `relativeLeviLinearPairingAverage` \(P\), \(T+X\), \(\varphi\),
   \(\psi\) minus \(C(0)\) lies in `IsPolyExpWithin` \(S\) \(b\).

The constant \(c_0\) depends only on \(P\), \(K\), \(\rho\) and the smoothness datum, not
on the forms, the labels or the truncation parameter.

## Proof

For integrability, the Library theorem `leviRightTranslatePeriod` writes the slice
pairing at \(T+X\) as \(\sum_{R\subseteq P}\int\) of the kernels
`relativeLeviGammaTranslateKernel` with displacement \(X\). The theorem
`integrable_relativeLeviGammaKernel_compact` makes each of these kernels integrable
on \(K\times\Gamma_R^1\backslash M_P(\mathbb A)^1\). Its slice integrals are then
integrable in \(k\) (`Integrable.integral_prod_left`), and so is their finite sum.

For the zero coefficient, `exists_relativeGammaShellContinuation` gives for each
\(R\subseteq P\) a constant \(c_0(R)\). For larger \(T\) it gives a meromorphic function
\(C_R\), regular at \(0\), that equals the \(R\)-th twisted integral wherever the
convergence condition `RelativeGammaShellConvergence` holds. It also shows that the
compact-averaged \(R\)-th kernel integral minus \(C_R(0)\) is a polynomial exponential
with exponents in `properRelativeGammaExponents`. The proof takes
\(c_0=\max_R c_0(R)\), \(C=\sum_R C_R\) and \(U=\bigcap_R U_R\), which is open and dense in
coordinates. The finite sum of meromorphic functions is meromorphic.
`exists_negativeCorootParameters_relativeGammaShellConvergence` gives for each \(R\) a
bound \(B_R\ge 0\) whose negative coroot region lies in the convergence region, and
\(B=\sum_R B_R\) serves all \(R\). The exponent set is the union of the sets
`properRelativeGammaExponents`, which omit \(0\) by
`zero_notMem_properRelativeGammaExponents`. The bound is the number of subsets times
\(\sum_R b_R\). The identity in \(X\) follows from `leviRightTranslatePeriod`, termwise
integration over \(K\) and Fubini (`integral_prod`).

## Provenance

This is the coefficient comparison behind the regularized integral in
[E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
series*, Clay Math. Proc. 13 (2011), §5.1, pp. 317–319](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=326):
the regularized value is the constant term of a polynomial exponential in the
truncation parameter. The relative twisted integrals are those of §7 (from p. 323).
The formulation with compact averages, lower-parabolic kernels and explicit
integrability hypotheses is specific to the Library.
