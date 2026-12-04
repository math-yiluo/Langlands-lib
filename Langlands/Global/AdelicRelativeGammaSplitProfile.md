# The polynomial-exponential density in the lower split coordinates

The module `Langlands.Global.AdelicRelativeGammaSplitProfile` defines the density of the
one-factor pairing in the relative split coordinates of a lower parabolic. It shows that
this density lies in one finite-dimensional space of polynomial exponentials, and that
the exponents do not vanish on the all-root cone directions.

Throughout, \(G\) is connected reductive over a number field \(F\) with a maximal split
torus \(T\), a generic cocharacter \(\nu\), relative root reflection data \(D\), a compact
subgroup \(K\) in good position for the minimal parabolic and a bijective real-linear
restriction \(X_F(P_0)\otimes\mathbb R\to X_F(T)\otimes\mathbb R\). Let
\(R\subseteq P\) be sets of simple roots, \(\iota_P\) the Levi inclusion of \(M_P\), and
\(x\in\mathbb R^{P\setminus R}\) the relative split coordinates. Let \(a_x\) be
\(\iota_P\) of `relativeSplitAdelicPoint` of the lower parabolic of \(M_P\) indexed by
\(R\), and \(\delta(x)\) its density `relativeSplitCoordinateDensity`, the inverse
modulus of that lower parabolic at the split point. Let
\(v=\) `splitCoordinateVector R P`, \(x\mapsto\sum_{\alpha\in P\setminus R}x_\alpha
(\alpha^\vee)_R\), where \((\cdot)_R\) is the projection `levelProjection` to the level
of \(R\).

## Definitions

`relativeGammaPairExponent R λ λ'` is
\(H\mapsto\langle\lambda+\overline{\lambda'}-2\rho_{P_R},H_R\rangle\) for complex
character parameters \(\lambda,\lambda'\) of \(P_R\). Here \(\rho_{P_R}\) is
`halfModulusParameter`, \(\overline{\lambda'}\) is `parameterConj`, and \(H_R\) is the
image of \(H\in\mathfrak a_0\) in the character dual of \(P_R\) (`toCharacterDual`).

`relativeGammaSplitProfile hP hle Tp φ ψ y x` is
\[
  \delta(x)\,\Lambda^{T,R}\varphi(a_xy)\,\overline{\psi_{Q_R}(a_xy)},
\]
with \(\Lambda^{T,R}\) the relative truncation `relativeTruncation` and \(\psi_{Q_R}\)
the constant term along \(Q_R\).

## Statements

`relativeGammaSplitProfile_mem_polyExpSpace`. Let \(P\) be simple, \(R\subseteq P\), and
let \(\varphi\) be continuous and left invariant under \(U_P(\mathbb A)M_P(F)\). Let
\(\lambda_j\) (\(j<k\)) and \(\lambda'_{j'}\) (\(j'<k'\)) be complex character parameters
of \(P_R\), and let \(f_j\), \(f'_{j'}\) satisfy `HasPolynomialOrbit` for \(Q_R\), their
label and degree \(n\), with \(\varphi_{Q_R}=\sum_j f_j\) and
\(\psi_{Q_R}=\sum_{j'}f'_{j'}\). Then for every \(y\in G(\mathbb A)\) the function
\(x\mapsto\) `relativeGammaSplitProfile` \(y\) \(x\) lies in `polyExpSpace` for the
exponents \(e_{j,j'}\circ v\), where \(e_{j,j'}=\) `relativeGammaPairExponent`
\(R\) \(\lambda_j\) \(\lambda'_{j'}\), and degree \(2n\).

`relativeGammaPairExponent_ne_zero_on_allRoot`. If the families satisfy
`HasRegularRelativePairLabels` relative to \(P\), then for all \(j,j'\) and every
\(\alpha\in P\setminus R\), \(e_{j,j'}\) does not vanish at \(v\) of the all-root cone
direction of \(\alpha\) (`coneEquiv (mixed_bijective …) univ (bvec α)`).

## Proof

By `relativeSplitPoint_spec`, \(a_x\) is the image of a point \(a\) of the positive
split component of \(P_R\) with height \(v(x)\), heights add under left multiplication
by \(a\), and \(\delta(x)=a^{-2\rho_{P_R}}\). The character logarithm of \(a\) is the
image of \(v(x)\) in the character dual
(`characterLog_eq_toCharacterDual_height`). The Library theorem
`relativeTruncation_mul_conj_constantTerm_expansion` expands
\(\Lambda^{T,R}\varphi(ay)\,\overline{\psi_{Q_R}(ay)}\,a^{-2\rho_{P_R}}\) as
\(\sum_{j,j'}p_j(\log a)\,\overline{q_{j'}(\log a)}\,
a^{\lambda_j+\overline{\lambda'_{j'}}-2\rho_{P_R}}\) with polynomials of degree at most
\(n\). Composing with the linear map \(x\mapsto\log a\) and multiplying gives
polynomials of degree at most \(2n\) (`mul_mem_pol`, `polynomialFunctions_conj`).

For nonvanishing, the negative \(H\) of the cone direction is the normalized edge of
`allRootCone_normalizedEdge`. It satisfies the hypotheses of the regularity test for
\(\alpha\), and its projection to \(\mathfrak a_P\) is zero. The test gives
\(e_{j,j'}(H)\ne 0\), hence \(e_{j,j'}(-H)\ne 0\).

## Provenance

The exponent \(\lambda+\overline{\lambda'}-2\rho\) is that of the pairing of the
constant terms in the inner product of truncated forms; compare the exponents
\(\mathcal E_Q(\varphi)+\mathcal E_Q(\psi)\) of [E. Lapid, *On Arthur's asymptotic inner
product formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §5.2,
p. 320](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=329), where the
modulus is absorbed into the measure. The relative split coordinates are those of the
Library's Iwasawa integration formulas.
