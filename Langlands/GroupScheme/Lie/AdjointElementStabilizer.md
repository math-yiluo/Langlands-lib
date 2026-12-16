# The adjoint stabilizer of a Lie element

`Langlands.GroupScheme.Lie.AdjointElementStabilizerStatement` expresses the
identification of centralizers with fibres of the universal stabilizer implicit
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.3, p. 32. The
statement uses the algebraic adjoint action through its defining point formula
on every test algebra. This formulation works for an affine group scheme over a
commutative ring \(k\).

* The scheme-theoretic centre acts trivially after every change of test scheme.
  This gives the hypothesis of `ActionStabilizer.centerToFibre`.
* Given a \(k\)-algebra \(K\) and a dual-number Lie element \(X\) over \(K\),
  `vectorPoints` gives the corresponding point \(x\) of the Lie scheme.
  Write \(H=G_K\) and \(Y\) for \(X\) viewed in the Lie kernel of \(H\).
  The inclusion of the fibre over \(x\) is a monomorphism representing
  `elementCentralizer H Y` on all test schemes over \(\operatorname{Spec} K\).
* For a tower \(k\to K\to A\), a point \(g\) of \(H(A)\) belongs to this
  fibre exactly when \(\operatorname{Ad}(g)X_A=X_A\), computed in the original
  group over \(A\). Here `affineBaseChangeEquiv` identifies the point of
  \(G(A)\), and `lieKernelMapLinear` changes the coefficients of \(X\).

Taking \(K\) to be an algebraically closed extension of a field gives the
geometric point comparison. No regularity condition is required.
