# Levi pairing integrability with one relatively truncated factor

The module `Langlands.Global.AdelicLeviPairingKernelOfFunctions` works with standard parabolics
`R ⊆ Q` in the canonical family. For two functions on `G(𝔸)`, `leviPairingKernelOf` inserts
their product with conjugation into the height kernel

`f₁(z g) · conj(f₂(z g)) · exp⟨ω, H_R(z) − H_Q(z)⟩ · τ_R^Q(H_0(z) − T)`.

The module proves absolute convergence for two relatively truncated functions with suitable
chart bounds and also allows either input to be an untruncated function. The application is the
unfolding at zero twist in the computation of the Levi pairing of square-integrable forms, as in
Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series* (2011),
§5.2, p.320. The chart estimates below adapt the two-truncation argument of
`AdelicLeviPairingSquareIntegrableKernel` to the product with one truncation.

## Estimate on the norm-one Levi quotient

The proof uses Siegel chart points \(m = u b x y \kappa\) of
\((R \cap M_Q)(F) \backslash M_Q(\mathbb A)^1\). Here \(b\) lies in the relative positive
split component of \(R \cap M_Q\) in \(M_Q\), and \(x\) lies in the Siegel chamber for \(M_R\).
Write \(x_b \in A_R\) for the lift of \(b\) used by the chart. The hypotheses
`HasRapidChartBound` and `HasModerateChartBound` give upper bounds for the norms of the functions
at \(\iota(m)g\), uniformly for \(g\) in a compact set. Both bounds have a majorant
\(\Theta_i(x_b)\) and a factor that grows at most exponentially in the size of the root
logarithms of \(x\). The rapid bound also has a factor decaying to each requested order in the
sum of the simple root logarithms of \(M_R\). The moderate bound is its order-zero consequence.

In `exists_lintegral_leviPairingKernelOf_le` the support of the chamber factor bounds the relative
root coordinates \(t_\alpha(b)\) from below. On this chamber each \(\Theta_i(x_b)\) is bounded by the
product of \(|x_b^{\rho_R}|\), a polynomial bound in the relative split coordinates, and
\(\exp(\sum_\alpha D_{i,\alpha}t_\alpha(b))\), up to a constant depending on the lower bound.
The product of the two half-modulus factors cancels the Iwasawa density in the \(b\) variable.
The inequalities \(D_{1,\alpha} + D_{2,\alpha} < 0\) give an integrable relative chamber
bound for twists sufficiently small on the projected coroots. A sufficiently large decay
order in the rapid bound yields an integrable majorant in the \(x\) variable. This gives
a single finite bound for the integrals of the norm over the fundamental domain, uniformly
for \(g\) in the compact set.

`exists_integrable_leviPairingOf_family` disintegrates along the split centre of \(M_Q\).
The compactly supported weight \(\beta\) in the \(A_Q\) coordinates keeps the translated
compact variables in a compact set. Measurability and rational invariance of the functions
give the corresponding properties of the kernel on the quotient.
`exists_integrable_leviPairingOf_of_eq` specializes this construction to the rational subgroup
and quotient measure used by `leviTwistedPairingIntegrand`.

## Partly truncated integrals

For \(R \subsetneq Q\), `exists_integrable_relativeTruncation_mul_of_squareIntegrable` takes
\(f_1 = \Lambda^{T,R}\phi\) with \(\phi \in \mathcal A_Q^2\).
`exists_interpolation_relativeTruncation_of_squareIntegrable` interpolates the split orbits
of \(f_1\) at finitely many fixed points of \(A_R\) and bounds the interpolation coefficients
using the signs of the exponents of the constant term \(\phi_R\): its exponents for the
ordinary action of \(A_R\) are \(\lambda_k = \mu_k + \rho_R\), and the normalized exponents
\(\mu_k\) have real parts with strictly negative coefficients on the simple roots of \(M_Q\)
outside \(M_R\) (Mœglin–Waldspurger, I.4.11, pp. 74–77; Lapid 2011, §6, proof of Lemma 6,
p. 322). The shift \(\rho_R\) is the source of the factor \(|x_b^{\rho_R}|\) in the bound of the
interpolation coefficients.
`hasRapidChartBound_of_interpolation` combines this interpolation with the torus-translate
decay hypothesis `hLG` to obtain the rapid chart bound. The measurable, rationally invariant
second function \(f_2\) is assumed to have a moderate chart bound with majorant
\(a \mapsto |a^{\rho_R}|\). Its relative exponents \(D_{2,\alpha}\) are taken to be zero.

For \(R = Q\), `integrable_relativeTruncation_mul_of_squareIntegrable_self_at_zero` uses the
same chart argument. The equivariance of \(\phi\) by the half-modulus of \(Q\) is preserved by
relative truncation, so evaluating at the identity of \(A_Q\) gives the interpolation
formula with a single coefficient \(a^{\rho_Q}\). The index of \(Q\) in its own intrinsic
Levi is the full-group index, so there are no relative simple roots. Both majorants are the
norm of the half-modulus, and the condition on the sum of their relative exponents is vacuous.

The diagonal result and `integrable_relativeTruncation_mul_of_squareIntegrable_at_zero` for
proper inclusions give absolute integrability of the mixed term on
\(K \times (R \cap M_Q)(F) \backslash M_Q(\mathbb A)\), with the twist set to zero and
the character weight set to \(m^{-(\rho_Q+\overline{\rho_Q})}\).
