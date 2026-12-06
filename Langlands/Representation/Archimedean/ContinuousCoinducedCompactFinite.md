# Finite vectors of compact continuous coinduction

For a continuous homomorphism \(M \to K\) into a compact group and a
representation of \(M\) on a finite-dimensional complex normed space \(V\),
the compact section space consists of continuous functions \(K \to V\)
satisfying left covariance. The covariance equations are closed conditions
on the section space. Right translation is jointly continuous by continuity
of evaluation on the compact domain.

The admissibility proof uses evaluation at the identity. If \(T\) intertwines a
finite-dimensional matrix representation \(\tau\) with the section action, then
\((Tx)(k) = (T(\tau(k)x))(1)\). Evaluation thereby injects the intertwiner space
into a finite-dimensional space of linear maps to \(V\). The covariance
conditions and completeness of \(V\) give completeness of the section space.
Applying `compactFiniteEquiv_of_dense` then identifies its compact-finite
representation with that of any complete, jointly continuous realization
receiving a continuous equivariant injection of dense range.
