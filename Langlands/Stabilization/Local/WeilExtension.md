# Extension of a local Weil class

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, p. 1253, reduce the extension of a local cocycle to
equivariant extension of its character on the splitting field.
`Langlands.Stabilization.Local.WeilExtension.Statement` formulates
this step at a finite place with a unique prolongation to the Galois
splitting field \(E/F\).

Write \(q:W_F\to\Gamma=\operatorname{Gal}(E/F)\) for the projection,
\(j:W_{F_p}\to W_F\) for a local Weil map and
\(\pi:\ker q\to C_E\) for `WeilAbelianization.toClasses` to the idèle
class group. Let \(A\xrightarrow{d}B\) be a two-term complex of
abelian groups with \(\Gamma\)-action as in `WeilLocalization.Terms`,
with \(A\) a topological group. Fix a local class \(x\) for this
complex and a continuous homomorphism \(\psi:C_E\to A\).

There is a unique global class localizing to \(x\) with splitting
character \(\psi\circ\pi\) if and only if

* \(\psi\) is equivariant for \(\Gamma\),
* its image lies in \(\ker d\),
* \(\psi\circ\pi\circ j\) on \(\ker(q\circ j)\) is the splitting
  character of \(x\).

Here `onKernel` restricts \(j\) to the indicated kernels. The
formulation uses the absolute Weil groups and records the idèle
class coordinates via the relative level \(E\). For `TwistedTerms.terms`
the differential comes from \(1-\hat\theta\) followed by projection
modulo the dual centre. The construction of a suitable \(\psi\) is
the additional character extension problem in X.9.
