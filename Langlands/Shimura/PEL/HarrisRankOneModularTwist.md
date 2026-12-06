# Modular twists on the signed norm-one Harris line stabilizer

Let \(D\) have rank \(r+1\) and signature \((r,1)\) at the distinguished
real place, with \(r>0\). Let \(P_1\) be the signed norm-one stabilizer of the
isotropic line, \(K_c\) the norm-one compact subgroup, and
\(\lambda=\) `harrisRealRankOneLogWeight` the relative logarithm on \(P_1\).
The modular character of \(P_1\) is
\(\Delta(p)=\exp(2r\lambda(p))\), proved in
`Langlands.Shimura.PEL.HarrisNormOneStabilizerModular`. For the parabolic
subgroup of \(U(r,1)\) fixing an isotropic line this is the usual
\(2\rho = 2r\alpha\).

## Twist

`harrisNormOneModularTwist ρ` is the exponential twist
`coinductionExponentialTwist` of an action \(\rho\) of \(P_1\) on a complex
normed space, taken at parameter \(r\) with respect to
`harrisNormOneRankOneLog`. It is the action
\(p\mapsto \exp(r\lambda(p))\,\rho(p)\)
(`harrisNormOneModularTwist_apply`). Since \(\lambda\) vanishes on
\(P_1\cap K_c\), the twist agrees with \(\rho\) there
(`harrisNormOneModularTwist_compact`). It is jointly continuous whenever
\(\rho\) is (`continuous_harrisNormOneModularTwist`). If \(\rho\) is
isometric, the twist scales norms by \(\exp(r\lambda(p))\)
(`norm_harrisNormOneModularTwist`).

## Modular covariance and unitary realizations

The remaining results assume that \(A\) is finite over \(\mathbb Q\).

`sq_norm_eq_modularCharacter_of_norm_eq`: suppose an action \(\pi\) of
\(P_1\) on an inner-product space satisfies
\(\|\pi(p)x\|=\exp(r\lambda(p))\|x\|\). Then
\(\|\pi(p)x\|^2=\Delta(p)\|x\|^2\), because
\(\exp(r\lambda)^2=\exp(2r\lambda)\).

`exists_harrisNormOneRankOneUnitaryRealization_of_norm_eq` feeds this
covariance into `exists_harrisNormOneRankOneUnitaryRealization`. Take a
finite-dimensional, jointly continuous \(\pi\) with this norm scaling, and let
\(\tau\) be its restriction to \(P_1\cap K_c\). Fix any Haar measure on
\(G_1\). For every \(t\in\mathbb R\), the compact picture
`harrisNormOneRankOneCompactAction` at the imaginary parameter \(it\) then has
the following data:

- a complex Hilbert space \(H\);
- a continuous unitary representation \(\beta\) of \(G_1\) on \(H\), with an
  orthogonal decomposition into closed irreducible invariant subspaces;
- an injective intertwiner with dense range from the continuous
  \(\tau\)-covariant sections on \(K_c\) into \(H\).

`exists_harrisNormOneModularTwistUnitaryRealization` specializes this to
\(\pi=\) `harrisNormOneModularTwist ρ` for an isometric, jointly continuous,
finite-dimensional action \(\rho\) of \(P_1\). Here \(\tau\) is the
restriction of \(\rho\) to \(P_1\cap K_c\), which agrees with the restriction
of the twist.

Classically, the twist by \(\Delta^{1/2}=\exp(r\lambda)\) is the
normalization of parabolic induction, and normalized induction from a unitary
representation is unitary along the imaginary axis. These theorems are that
statement for the compact picture on the signed norm-one group.
