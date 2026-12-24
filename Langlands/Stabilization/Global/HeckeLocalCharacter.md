# Spherical eigenvalues at a single finite place

`HeckeSpectrum.SatakeSurjective` is the local converse to the field
`HeckeSpectrum.character` of `HeckeClass`. It asks that every function
on the local group satisfying `IsSphericalCharacter` be an evaluation
of a Frobenius class at each place outside `bad`. This is an input about
the chosen parametrization. The argument below does not prove the Satake
isomorphism.

Let \(S\) be a finite set of finite places and \(p\notin S\). Denote by
\(i_p\) the insertion at \(p\). The lemma `atOnePlace_eq_ofPlace`
identifies the insertion used for the spectral labels with the group
homomorphism `ofPlace` by comparing all projections. It sends the local
level into the outside level and the local centre into the adelic centre.

`HeckeSpectrum.transversal_ofPlace` sends any set of representatives for
\(K_p g K_p / K_p\) to representatives for the corresponding quotient by
the outside level. For two outside level elements \(a,b\), the test
that \(i_p(x)^{-1} a i_p(g)b\) belongs to the outside level reduces to
the local test at \(p\). At every other place the inserted factors are
the identity. This gives both existence and uniqueness of representatives.

For a norm-preserving complex representation \(\rho\), let \(x\) be a
nonzero outside fixed vector in a subspace satisfying the outside
`HasSphericalCharacter` condition with eigenvalues \(c\).
`HeckeSpectrum.local_spherical` uses the normalized coefficient

\[
  \varphi(g)=\frac{\langle x,\rho(i_p(g))x\rangle}{\langle x,x\rangle}.
\]

Invariance of \(x\) and the inner product give bi-invariance. Insert the
transversal, apply the outside eigenvalue equation and pair with \(x\)
after left translation. This proves the local spherical equation for
\(c\circ i_p\). Compact openness gives finite transversals by
`exists_isDoubleCosetTransversal`.

For a central element the singleton is a transversal. Evaluating the
equation on \(x\) and cancelling the nonzero vector proves `central_value`
without an extra index or volume. Finally `exists_compatible_family`
assumes `SatakeSurjective`, inclusion of the bad places in \(S\), and a
continuous central character acting on \(x\), trivial on the rational
centre and extending the prescribed character. Choose a Frobenius class
at each place outside \(S\) and apply `central_value` there. This gives
the required element of `CAAt` with the given eigenvalues, including the
central agreement at every place outside \(S\).
