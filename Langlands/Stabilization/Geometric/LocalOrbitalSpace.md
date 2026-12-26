# Central projection and the ordinary local orbital quotient

The construction combines the description of almost compact orbital functions in
J. Arthur, *A stable trace formula III. Proof of the main theorems*, §3, p. 28,
with the central projection used in §7, Lemma 7.1, p. 95. It connects the orbital
integrals of `LocalOrbitChart` to `Endoscopy.Weighted.OrbitalGerm.OrbitalSpace`,
which supplies the orbit bound for the germ construction in §3.

## Compact tests

Let \(M\) be a locally compact Hausdorff totally disconnected group, \(Z\) a
closed central subgroup, \(\omega\) a locally constant unitary character of
\(Z\), and \(dz\) a Haar measure on \(Z\). Assume that every fibre on \(Z\)
of the linear part of the height chart \(D\) is compact. The linear map
`centralCompactAverage` sends a Schwartz–Bruhat test \(f\) on \(M\) to
\[
 F(x)=\int_Z\omega(z)f(zx)\,dz.
\]
It takes values in `centralCompact D Z ω.toMonoidHom`. In particular the
central character of the function is \(\omega^{-1}\). Its support projects
into the image of the compact support of \(f\) in \(M/Z\). Local constancy
makes the nonzero set closed, so the whole closed support lies in
\(Z\operatorname{supp}(f)\). A compact open subgroup fixing \(f\) on both
sides fixes \(F\) on both sides by centrality. Now
`mem_ac_of_hasCompactSupportModulo` gives compact support on every height fibre.

For `surjective_centralCompactAverage` the reverse identification matters.
A test in `centralCompact` is locally constant by its uniform level, and its
nonzero set has closed image in \(M/Z\) by equivariance. This image lies in
the projection of a compact set and is compact. The function thus belongs to
`Hecke.CentralCharacterTest`, so `Ordinary.Local.centralProjection` gives a
compact lift for precisely the chosen character and Haar measure.

## Orbital values and support

Fix lifts \(y_t\), right invariant quotient measures \(m_t\) on
\(M_{y_t}\backslash M\), and integrability of all compact orbital integrands
as in `centralOrbitChart`. For any set \(S\) of indices \(j=(z_j,t)\), the
map to the orbital quotient is the central average followed by `classOf`.
At \(j\) its value is
\[
 \int_{M_{y_t}\backslash M} F(z_j x^{-1} y_t x)\,dm_t(x).
\]
These are the unscaled integrals for the specified measures. The proof uses
`centralOrbitChart_almost`, removing the height cutoff on the orbit. There is
no interchange of the integrals over the centre and the orbit.

`centralConjugation` is the action of \(Z\times M\) on \(M\) sending
\(x\) to \(z g x g^{-1}\). On pulling a test back by this action, its
average becomes \(\omega(z)^{-1}F(gxg^{-1})\). The change of variables
\(x\mapsto xg^{-1}\) in the centralizer quotient proves that the orbital
class transforms by \(\omega(z)^{-1}\). This uses right invariance of
\(m_t\) and the centrality of \(z_j\).

For `centralOrbitSpace`, assume also that \(M\) is σ-compact and
\(\pi:M\to Y\) is continuous, invariant under this action and has each
fibre covered by finitely many such orbits. The class of \(j\) is
\(\pi(y_t)\). If \(f\) vanishes on that fibre then every integrand in the
two successive integrations vanishes, proving the support condition. Van
Dantzig's theorem gives the required nonarchimedean group structure. For a
commutative Levi, `commutativeOrbitSpace` uses the quotient map to \(M/Z\)
and proves the fibre and invariance conditions directly.

For any `OrbitalSpace` with a locally compact Hausdorff totally disconnected
class space, `finiteDimensional_localTests_of_orbitalSpace` applies the
fibre-dimension part of `OrbitalGerm.orbitalSupport`. Together with
`Local.Weighted.ordinaryShalikaLaws` this gives
`isGerm_shalikaGerm_of_orbitalSpace` for the singleton Shalika projections.
The general construction leaves the semisimple class map and its finite-orbit
property as geometric inputs. It does not assert that the chosen indices
exhaust the regular classes or compare weighted orbital integrals.
