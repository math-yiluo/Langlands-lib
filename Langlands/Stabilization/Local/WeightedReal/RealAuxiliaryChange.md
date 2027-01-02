# Change of auxiliary extension over the reals

`RealAuxiliaryChangeStatement` isolates the passage from the first to the
second assertion of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, V.2.1 (1), printed p. 492, using (6), pp. 496–497.
The fibre product convention is that of V.1.4, p. 479, just before (5).

## Test functions and the two quotients

Use two real auxiliary charts \(Y,Z\) and the measures in their stable
data, in fixed Haar coordinates. Write \(\pi_Y,\pi_Z\) for the projections
to the underlying groups and \(a\) for the homeomorphism `A.base`. On
points with \(a(\pi_Y p)=\pi_Z q\) the change of tests is
\[
                 (A f)(q)=w(p,q) f(p).
\]
Here \(w=\texttt{A.weight}\) has central character
\(\lambda_Y\times\lambda_Z^{-1}\). It corresponds to the inverse of the
function \(\tilde\lambda_{\natural,\flat}\) in V.1.4, since the tests on
each side transform by \(\lambda^{-1}\). `Glue` includes smooth local
lifts in both directions. `A.Equivariant` requires compatibility with
\((x,y,z)\mapsto xy^{-1}z\) on the fibre product and the same law for
the multiplier.

`A.Covers` requires coherence of the orbital measures on both sides and
paired regular stable classes covering each side. Each pair has a bijection
of rational representatives with matching projected discriminants,
measure-preserving identifications on the full-centralizer quotients
and the common multiplier on corresponding conjugates. The individual
auxiliary orbital integrals use the square root of the absolute projected
moving determinant. Stable orbital integrals sum these over the chosen
representatives.

Write \(B,C\) for the two invariant auxiliary quotients, \(S_Y,S_Z\)
for the stable quotients and \(q_Y,q_Z\) for their stabilization maps.
There is a continuous linear equivalence \(e:B\to C\) induced by \(A\).
For any set \(R\) in the second base, \(e^*\rho\) is supported over
\(a^{-1}R\) exactly when \(\rho\) is supported over \(R\). For any
systems of stable representatives, the stable equivalence
\(d=\texttt{A.stableEquiv}\) satisfies \(d q_Y=q_Z e\).

## Stable images

Let \(M,N\) be complex subspaces of the continuous invariant duals for
the compactly supported tests upstairs, with trivial orbital character.
Write \(I_Y(M),I_Z(N)\) for `realAuxiliaryImage`, the images of their
geometric parts by the germ rule of `RealAuxiliaryImage`. Assume
\[
           e^*\rho\in I_Y(M) \quad\Longleftrightarrow\quad
           \rho\in I_Z(N)
\]
for all continuous \(\rho\). Then \(d^*\) identifies the corresponding
`realStableImage` spaces on the stable quotients. If both subspaces
satisfy `RealFibreConditions` for their respective derived inclusions,
then also
\[
  e^*\rho\in I_Y(M\cap D_Y^{\rm st})
       \quad\Longleftrightarrow\quad
  \rho\in I_Z(N\cap D_Z^{\rm st}),
\]
where \(D^{\rm st}\) denotes `regularStableDual`, the annihilator of the
common stable orbital kernel on compact tests.

The named premises `Transfer.Archimedean.OrbitalStatement` and
`Transfer.Archimedean.CentralAverageStatement` belong to Endoscopy.
The central Haar measures are arbitrary, with averaging against
\(\lambda\) as in `RealAuxiliaryImage`. To derive the result, the paired
representatives compare the individual orbital kernels, and `Glue.support`
compares supports. Pullback along stabilization detects geometric support
on the stable quotient since its tests have the same underlying functions.
The commuting square therefore transports the stable subspaces, and the
stable intersection identity of `RealAuxiliaryImageStatement` yields the
last equivalence. This reduction leaves the invariant image comparison and
the verification of the fibre conditions for the recursive spaces separate.
