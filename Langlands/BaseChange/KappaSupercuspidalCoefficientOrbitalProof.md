# Schur smearing for the determinant-weighted elliptic coefficient integral

The module `Langlands.BaseChange.KappaSupercuspidalCoefficientOrbitalProof`
proves `Langlands.BaseChange.KappaSupercuspidalCoefficientOrbitalStatement` as
the theorem `kappaSupercuspidalCoefficientOrbital`. The theorem is
universe-polymorphic in both independent universe parameters of the statement,
those of the field and of the representation space.

## Setting

Let \(F\) be a nonarchimedean local field of characteristic zero, \(n>0\),
\(G=\mathrm{GL}_n(F)\) with center \(Z\), and \(\mu\) a Haar measure on
\(Q=G/Z\). Let \(\pi\) be an irreducible supercuspidal representation on \(V\).
The hypothesis `IsCentralFormalDegree μ π d` gives \(d>0\) and the Schur
relations: for vectors \(v_1,v_2\) and smooth functionals \(\ell_1,\ell_2\), the
function \(xZ\mapsto\ell_1(\pi(x)v_1)\,\ell_2(\pi(x^{-1})v_2)\) is
\(\mu\)-integrable with integral \(d^{-1}\ell_2(v_1)\ell_1(v_2)\). The
character \(\kappa\) of \(F^\times\) is unitary, locally constant and trivial on
\(\det Z\), and `IsKappaIntertwiner κ π A` says that \(A\ne0\) and
\(\pi(x)A=\kappa(\det x)\,A\,\pi(x)\) for all \(x\). For a Haar measure \(\nu\)
on \(G\) and a test function \(f\), \(\pi(f)=\int f(t)\pi(t)\,d\nu(t)\) has finite
rank, and the twisted distribution `twistedDistribution` sends \(f\) to
\(\operatorname{tr}(\pi(f)A)\).

For a vector \(v\) and a smooth functional \(\ell\), put
\[
c^{v,\ell}_t(xZ)=\kappa(\det x)^{-1}\,\ell\bigl(\pi(x^{-1}tx)Av\bigr),
\]
which is well defined on \(Q\) because \(\kappa\circ\det\) is trivial on \(Z\).
In Lean, \(c^{v,\ell}_t\) is the inverse of the central-quotient character
`quotientWeight κ hZ` times `orbitCoefficient π (A v) ℓ t⁻¹`.

## Step 1: Schur orthogonality for one test function

The private lemma `conjugatedTwistedTestIntegral` takes a right-invariant Haar
measure \(\nu\), a test function \(f\), \(v\) and \(\ell\). It produces a function
\(a\) on \(Q\) with \(a(xZ)=\ell\bigl(\pi(x)^{-1}\pi(f)A\pi(x)v\bigr)\) and
\(\int_Q a\,d\mu=d^{-1}\ell(v)\operatorname{tr}(\pi(f)A)\).

Because \(\kappa\) is locally constant and the determinant is continuous, the
kernel of \(\kappa\circ\det\) is an open subgroup. By
`Hecke.TestFunction.commonCompactOpenBiInvariance` it contains a compact open
subgroup \(K\) under which \(f\) is bi-invariant. Admissibility makes the
\(K\)-fixed space \(V^K\) finite-dimensional, and
`Hecke.integratedActionToFixed` gives \(\pi(f)\) as a map into \(V^K\). Take a
basis \((w_i)\) of \(V^K\) with coordinate forms \(b_i^*\), and put
\(\lambda_i=b_i^*\circ\pi(f)\circ A\). Each \(\lambda_i\) is \(K\)-invariant, hence
a smooth functional. Right \(K\)-invariance of \(f\) gives
\(\pi(f)\pi(k)^{-1}=\pi(f)\) (`Character.integratedAction_right_input`). Since
\(\kappa(\det k)=1\), the intertwining relation gives
\(A\pi(k)^{-1}=\pi(k)^{-1}A\). Then
\(\pi(f)Au=\sum_i\lambda_i(u)\,w_i\) for every \(u\).
The Schur relation for \((v,w_i,\lambda_i,\ell)\) integrates
\(xZ\mapsto\lambda_i(\pi(x)v)\,\ell(\pi(x)^{-1}w_i)\) to
\(d^{-1}\ell(v)\lambda_i(w_i)\). The sum of these functions is \(a\). The sum
\(\sum_i\lambda_i(w_i)\) is the matrix trace of \(\pi(f)A\) restricted to
\(V^K\) in the basis \((w_i)\), which is \(\operatorname{tr}(\pi(f)A)\) by
`FiniteRankEnd.trace_eq_of_factorization`.

## Step 2: smearing near the elliptic element

The private lemma `exists_open_weightedIntegral_mul_trace` fixes \(v\),
\(\ell\) and a regular elliptic \(\gamma\). The quotient map \(G\to Q\) is open, so
`quotientWeight κ hZ` is continuous and the inverse weight is a continuous
function on \(Q\). In characteristic zero \(\gamma^{-1}\) is regular
elliptic (`isRegularElliptic_inv`). Applied to \(Av\), \(\ell\) and
\(\gamma^{-1}\), `exists_open_eq_orbitCoefficient` gives an open neighbourhood
\(U\) of \(\gamma^{-1}\) and a compact \(C\subseteq Q\). For \(t^{-1}\in U\), the
function \(c^{v,\ell}_t\) is supported in \(C\) and equals
\(c^{v,\ell}_\gamma\). In particular \(c^{v,\ell}_\gamma\) is continuous with
compact support, hence integrable. The lemma's neighbourhood of \(\gamma\) is
\(U'=\{t: t^{-1}\in U\}\).

Let \(\nu\) be a Haar measure on \(G\) and \(f\) a test function supported in
\(U'\). On \(\mathrm{GL}_n(F)\), \(\nu\) is right-invariant
(`generalLinear_haar_rightInvariant`). The function
\((t,q)\mapsto f(t)\,c^{v,\ell}_t(q)\) on \(G\times Q\) is continuous, because
coefficients of a smooth representation are locally constant
(`isLocallyConstant_coeff`) and conjugation is jointly continuous
(`continuous_conjugate_inv`). It is supported in
\(\operatorname{supp}f\times C\), so it is integrable for \(\nu\times\mu\) and
the two iterated integrals agree (`integral_integral_swap`).

- Integrating over \(Q\) first gives \(f(t)\int_Q c^{v,\ell}_\gamma\,d\mu\) for each
  \(t\), so the double integral is
  \(\bigl(\int_G f\,d\nu\bigr)\bigl(\int_Q c^{v,\ell}_\gamma\,d\mu\bigr)\).
- Integrating over \(G\) first at \(q=xZ\) gives
  \(\kappa(\det x)^{-1}\int_G f(t)\,\ell(\pi(x)^{-1}\pi(t)\pi(x)Av)\,d\nu(t)\).
  The intertwining relation gives
  \(\kappa(\det x)^{-1}\pi(x)Av=A\pi(x)v\). Moving the functional
  \(\ell\circ\pi(x)^{-1}\) inside the integral (`Hecke.integratedAction_dual`)
  identifies this with \(\ell(\pi(x)^{-1}\pi(f)A\pi(x)v)=a(xZ)\) from Step 1.

Step 1 then gives
\[
\Bigl(\int_G f\,d\nu\Bigr)\Bigl(\int_Q c^{v,\ell}_\gamma\,d\mu\Bigr)
=d^{-1}\ell(v)\operatorname{tr}(\pi(f)A).
\]

## Step 3: the local value and every coefficient

The representation is smooth and irreducible, so
`exists_smoothDual_apply_ne_zero` gives a smooth functional \(\ell_0\) and a
vector \(v_0\) with \(\ell_0(v_0)\ne0\). Put
\[
\Theta=\frac{\int_Q c^{v_0,\ell_0}_\gamma\,d\mu}{d^{-1}\ell_0(v_0)}.
\]
Step 2 for \((v_0,\ell_0)\) gives
\(\operatorname{tr}(\pi(f)A)=\Theta\int_G f\,d\nu\) for every Borel Haar measure
\(\nu\) and every test function \(f\) supported in the open neighbourhood of
\(\gamma\). This is `HasTwistedCharacterValue π hπ.1 A γ Θ`.

For arbitrary \(v\) and \(\ell\), the function \(c=c^{v,\ell}_\gamma\) satisfies
\(c(xZ)=\kappa(\det x)^{-1}\ell(\pi(x^{-1}\gamma x)Av)\), and Step 2 makes it
integrable. To compute its integral, `exists_isCompact_isClopen_subset` gives a
compact open \(K\ni\gamma\) inside both neighbourhoods of \(\gamma\) from Step 2,
for \((v_0,\ell_0)\) and for \((v,\ell)\). Take a Haar measure \(\nu\) and the
characteristic function of \(K\) as test function. Its integral \(\nu(K)\) is
finite and nonzero. Comparing Step 2 for \((v,\ell)\) with the formula for
\(\Theta\) gives
\(\nu(K)\int_Q c\,d\mu=d^{-1}\ell(v)\,\Theta\,\nu(K)\). Cancelling \(\nu(K)\)
gives \(\int_Q c\,d\mu=d^{-1}\ell(v)\Theta\).

## Dependencies

The Schur relations enter only through the hypothesis
`IsCentralFormalDegree μ π d`. The uniform elliptic support is
`exists_open_eq_orbitCoefficient` in
`Langlands.JacquetLanglands.EllipticCoefficientLocalSupport`. The proof uses no
trace formula. The route is the supercuspidal coefficient argument cited on
the statement page: Deligne–Kazhdan–Vignéras, Introduction §g, with the
intertwiner convention of Henniart–Lemaire, §4.2.
