# The twisted Levi quotient integral in the relative split shell

The module `Langlands.Global.AdelicRelativeGammaShellTwist` computes the shell profile of
the twisted two-factor kernel `leviPairingKernel` and compares it, after integration
over the lower norm-one variable, with the one-factor split profile.

The setting and the shell coordinates are those of
`Langlands.Global.AdelicRelativeGammaShellProfile`: sets of simple roots
\(R\subseteq P\) with \(Q_R\le Q_P\), shell base \(Y=M_R^P(\mathbb A)^1\times K_P\), split
coordinates \(x\in\mathbb R^{P\setminus R}\), split point \(b_x\) with density
\(\delta(x)\), and \(v=\) `splitCoordinateVector R P`. Write \(H_R\) for `levelProjection`
to the level of \(R\), \(\tau_R^P\) for `tau` and \(\Lambda^{T,R}\) for the relative
truncation.

## Definition

`relativeGammaShellTwist hPs Tp ω x` is
\(e^{\omega(H_R(v(x))-H_P(v(x)))}\,\tau_R^P(v(x)-T)\).

## Statements

`relativeGammaShellKernelProfile_twist`. Let \(P\) be simple, \(R\subseteq P\), \(T\)
a truncation parameter, \(\omega\) a complex linear form on \(\mathfrak a_0\), and
\(\varphi,\psi\) continuous and left invariant under \(U_P(\mathbb A)M_P(F)\). For
\(g\in K\) and \(z=(y,x)\), let \(w=b_x\,y_g\) with \(y_g\) the shell base point. Then the
shell profile of \(m\mapsto\) `leviPairingKernel` \(R\), \(P\), \(T\), \(\omega\),
\(\varphi\), \(\psi\) at \(\iota_P(m)\) and \(g\) is
\[
  \delta(x)\,\Lambda^{T,R}\varphi(w)\,\overline{\Lambda^{T,R}\psi(w)}\cdot
  \text{relativeGammaShellTwist}(T,\omega,x).
\]

`exists_relativeGammaShellTwistFibre_eq`. Let \(K\) be maximal compact, \(\rho\) a closed
matrix embedding, \(G\) smooth of relative dimension \(d\), \(Q_R\le Q_P\), \(P\) simple and
\(R\subseteq P\). There is \(c_0\in\mathbb R\) such that for all \(\varphi,\psi\)
automorphic on \(Q_P\) (`IsAutomorphicOn` for the infinite part of \(K\) and \(\rho\)), all
\(T\) with \(\alpha(T)>c_0\) for every simple \(\alpha\), all \(\omega\), \(g\in K\),
\(k_P\in K_P\) and \(x\),
\[
  \int\text{profile}_{\text{twisted}}((m,k_P),x)\,dm
  =\int\text{relativeGammaSplitProfile}(T,\varphi,\psi)(y_g,x)\,
    \text{relativeGammaShellTwist}(T,\omega,x)\,dm,
\]
with \(y=(m,k_P)\) and both integrals for `relativeGammaShellLeviMeasure`. The left side is
the twisted kernel profile; the right side has \(\psi\) untruncated and replaced by its
constant term along \(Q_R\).

## Proof

For the profile, the shell point is \(u\,b_x\,y_g\) with \(u\) in the radical of
\(Q_R\) (`map_intrinsicRadical_mem`). The height and both truncated forms are unchanged
by \(u\) (`height_familyRadical_mul`, `relativeTruncation_familyRadical_mul`). The base
point has height in the coroot span of \(R\) (`relativeCutoffLowerLeviHeight`).
Shifting by such a vector changes neither \(\tau_R^P\) nor
\(H_R-H_P\) (`relativeCutoffs_add_lowerCorootSubspace`), and by
`relativeSplitPoint_spec` the height of \(b_xy_g\) is \(v(x)+H_0(y_g)\). The integrand
is therefore constant in the radical variable, and the radical measure has mass one
(`normalizedHaarMeasure_fundamentalDomain`).

For the fibre identity, the constant \(c_0\) is that of the Library theorem
`exists_relativeTruncation_projectionPairing` for \(Q_R\). The split point commutes with
the lower Levi (`commute_positiveSplitComponent_levi`), so the integrand is a function of
\(\iota_R(m)\cdot\text{base}\). The intrinsic isomorphism of the lower Levi of \(M_P\) with
\(M_R\) (`intrinsicNestedLeviIso`) transports the integral over the fundamental domain to
\(M_R(F)\backslash M_R(\mathbb A)^1\), up to one positive scalar on both sides
(`normOneQuotientIsoHaar`). There the projection pairing applies to the constant terms
along \(Q_R\), which are automorphic (`constantTermAutomorphy`):
\(\int\Lambda^{T,R}\varphi\,\overline{\Lambda^{T,R}\psi}
=\int\Lambda^{T,R}\varphi\,\overline{\psi_{Q_R}}\), because relative truncation along
\(R\) of a function equals that of its constant term along \(Q_R\)
(`relativeTruncation_familyConstantTerm`). Both integrands are invariant under the rational
points (`relativeTruncation_rationalParabolic_mul`).

## Provenance

The two-factor integrand is the lower-parabolic summand of Lapid's twisted integral
\(I_P(\varphi,\psi,\chi_C,T,\omega)\) [E. Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §5.2,
p. 320](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=329). The
projection property is that of Arthur's truncation operator, used there in the identity
\(\int\Lambda^{T,P}\varphi\,\psi\,\tau_P=\int\Lambda^{T,P}\varphi\,\Lambda^{T,P}\psi\,\tau_P\)
on the same page.
