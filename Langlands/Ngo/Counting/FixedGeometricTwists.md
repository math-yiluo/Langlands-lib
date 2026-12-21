# Rational points of the geometric group of twists

`FixedGeometricTwistsStatement` gives the identification used for the
arrows between objects with the same twist in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, proof of Proposition 8.2.5, p. 145.

Take integral Laurent coordinates \(E=K((t))\), with \(K\) algebraically
closed, for the completed maximal unramified extension of a nonarchimedean
local field \(F\), together with a compatible disc isomorphism and the
transported geometric Frobenius \(\tau\). Let \(T/F\) be a torus and \(M\)
a smooth integral model with geometrically connected fibres. Suppose
\(s\) acts on its geometric framed twists \(P\) by applying \(\tau\) to
representatives. Write \(\kappa:T(E)\to P\) for the generic loop class map
and \(\pi\) for its composite with extension of points from \(F\).

Then \(\kappa\) is onto with kernel \(M(\mathcal O_E)\), and \(\pi\) has
kernel \(M(\mathcal O_F)\) and image \(P^s\). There is a group isomorphism
\[
T(F)/M(\mathcal O_F)\simeq P^s
\]
whose value on the coset of \(z\) has underlying twist \(\pi(z)\).
Here `TwistedCoset.rational s` is the fixed subgroup of the single
automorphism \(s\).
