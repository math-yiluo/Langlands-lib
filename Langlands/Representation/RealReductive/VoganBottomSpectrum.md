# Separation of compact bottoms by the spectrum on the inducing type

Fix a character with grading point $Z$ and a theta-stable parabolic with the associated root geometry. `BottomSpectrum` gives sufficient spectral hypotheses for a compact Levi type $\mu$ at a scalar $z$.

* At a lift of $Z$ the infinitesimal action on $\mu$ is scalar, with value $z$ after adding the differential of the transfer determinant.
* At every lift of a distinct aligned compact conjugate of $Z$ all eigenvalues, after this same twist, have real part strictly below $\operatorname{Re}z$.

`le_lowerSpectrum` allows one to check the strict bound on eigenvectors of the ambient compact type inside a stable subspace. Generalized eigenspaces for the restriction of the real compact differential span the subspace. A Jordan chain of length two is excluded by `no_jordan` from `VoganCompactDifferential`, since the eigenvalue has zero real part. Induction on the annihilating power then reduces the check to ordinary eigenvectors. Multiplication of the differential by $i$ gives the imaginary direction.

`BottomSpectrum.eigenspace_eq` combines the stability results of `VoganBottomStability` with these two spectral checks. The twisted differential formula transfers the scalar and pulls back any eigenvector in the range to an eigenvector of $\mu$, using injectivity of a nonzero twisted intertwiner. Thus `TopConditions.eigenspace_eq` identifies the range with the entire eigenspace at $z$.

In `BottomSpectrum.separation`, two compact Levi types satisfying the conditions for the same $z$ and occurring as compact bottoms of the same ambient type have identical ranges. The induced linear equivalence respects the compact group actions because the common nonvanishing transfer determinant cancels. This suffices for equivalence of the compact types by `equivalent_of_group_equiv`.
