# The Haar modulus from an alternating form

`Langlands.Endoscopy.Generic.RadicalModulusStatement` supplies the relative
Haar character in `OrbitModulus` for use with the homogeneity of nilpotent
orbital integrals in AGIKMS, Appendix D.3, p. 184. This is a derived
criterion. Its model is the form $\omega_x(y,z)=\beta(x,[y,z])$ on a Lie
algebra with invariant nondegenerate pairing $\beta$. In this model the
radical is the infinitesimal centralizer. The formal statement needs only
the following properties of the form and local coordinates.

Let a second countable locally compact Hausdorff group $G$ act linearly on
$Y$, a finite dimensional vector space over a nonarchimedean local field
$F$. Let $x\in Y$. Assume the trilinear map $(a,b,c)\mapsto\omega_a(b,c)$
is invariant under simultaneous action and $\omega_x$ is alternating. Set
$S=\ker \omega_x$ and $d=\dim_F(Y/S)$.

The two maps $e:Y\to G$ and $e':S\to G_x$ agree in $G$ near zero on $S$.
Each satisfies `LocalHaarChart`, meaning that for some additive and group
Haar measures the map sends every compact subset of a neighborhood of
zero to a compact set of equal volume. The normalizations can be chosen
separately for the two maps. Assume for every $t\in F^\times$ there is a
$u\in G$ such that $ux=t^2x$ and $e(uy)=u e(y) u^{-1}$ near zero.

Then conjugation by $u$ normalizes $G_x$, and the Haar character of the
restriction divided by the ambient Haar character is $|t|_F^d$. This
criterion also applies to lower orbits. It leaves the construction of the
local volume charts and the square conjugators to the application.
