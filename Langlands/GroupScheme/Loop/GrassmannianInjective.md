# Reflection of equality of framed torsor classes

`Langlands.GroupScheme.Loop.GrassmannianInjectiveStatement` says that
for an affine flat group locally of finite presentation over \(k[[t]]\),
every injective map \(A\to B\) of coefficient \(k\)-algebras gives an
injection of Grassmannian sets. Thus if two torsors with punctured
frames become isomorphic compatibly with the frames over \(B[[t]]\),
they were already isomorphic with their frames over \(A[[t]]\).

This is an auxiliary separation property for the torsor description in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.1, p. 39.
It extends the injectivity question for loop cosets to arbitrary
torsors. The relevant algebra is that \(A[[t]]\) is the pullback of
\(A((t))\) and \(B[[t]]\) over \(B((t))\), by comparison of negative
coefficients. Flatness lets one use this comparison on a torsor.
The coefficient map itself may fail to be flat.
