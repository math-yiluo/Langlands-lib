# The real orbital pairing from the element laws

`RealPairingReductionStatement` concerns the extension in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.3,
printed p. 474, with the normalization in I.2.4, p. 34, and II.1.5,
p. 196. Fix the real twisted Levi data `X` and a continuous character
`w` of `G(ℝ)` whose restriction `leviCharacter D w` to `M(ℝ)` is unitary.
Use the charted spaces on the two groups from the statement, including the
finite-dimensional smooth manifold structure on the Levi.

Assume `ElementLaws V X w` for `weightedJ`. These are linearity in the test,
scaling by the ratio of the two Haar factors, covariance by the inverse
character under Levi conjugation with transported measure, and vanishing
when the character is nontrivial on the full stabilizer.

The conclusion includes integrability of the Levi orbital density on each
neutral quotient for every smooth compactly supported Levi test. Write `O t`
for the raw quotient integral without a discriminant, with point `p`, Levi Haar
measure `dm` and neutral centralizer measure `dh`. The span of the `O t`
is the orbital space `D_orb`. The MW generator is
$I_t=D^{\widetilde M}(p)^{1/2} O_t$, written `mwOrbitalGenerator τ O t`.
These generators have the same span by positivity of the Levi discriminant
root. There is a unique complex linear map from
`D_orb ⊗ Mes(M(ℝ))*` to the linear forms on the ambient test space tensored
with `Mes(G(ℝ))` satisfying

\[
  \Phi(I_t\otimes dm^*)(f\otimes dg)=\mathrm{weightedJ}(X,w,p,dg,dh,f).
\]

The element value uses the ambient discriminant of II.1.2, pp. 185–186,
unchanged. `RealOrbitalScalingStatement` precomposes the pairing on raw
generators in `RealOrbitalPairingStatement` with the inverse change of
generators on the orbital factor. The remaining inputs come from local finiteness
of the Levi orbital measures, local closedness of the twisted classes,
finite index of the neutral subgroup in the full centralizer and transport
of neutral subgroups by conjugation. The assertion leaves convergence of
the singular weighted formula to the elementwise theory.
