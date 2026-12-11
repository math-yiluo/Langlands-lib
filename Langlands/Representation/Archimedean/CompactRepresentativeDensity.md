# Density of representative functions on a compact group

The module proves the uniform density part of the compact Peter–Weyl theorem.
`compactLeftRegular` realizes left translation on Haar \(L^2\) with values in
a complex normed space. `compactLeftRegular_toLp` identifies this action on
continuous representatives with their inverse left translates.
Invariance of the measure gives isometries, and continuity of composition
with a measure-preserving map gives joint continuity of the action.

In the scalar case, for two distinct group elements \(x,y\), a continuous function that
separates \(x^{-1},y^{-1}\) gives a vector \(u\) whose translates by \(x,y\)
differ. The map from continuous functions to \(L^2\) is injective because
Haar measure is positive on nonempty open sets. By density of finite-orbit
vectors in the Hilbert space, a finite-orbit vector \(v\) has nonzero inner
product with the difference of the two translates of \(u\).

The function \(k\mapsto\langle \lambda(k)u,v\rangle\) separates \(x,y\).
Left translation of this coefficient corresponds to applying
\(\lambda\) to \(v\), so the coefficient belongs to the algebra of
finite-translation weights. The complex Stone–Weierstrass theorem now
gives `dense_finiteWeights_of_haar`.
