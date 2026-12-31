# Properness of characteristic data on a split torus

For the topology of geometric norm parameters in Mœglin–Waldspurger,
vol. 1, I.5.7, p. 134, it is useful to have continuous class functions with
compact inverse images on a maximal torus. This module gives an elementary
criterion for that purpose.

Over a normed field $K$ in which closed balls are compact, `pair` takes a
matrix in $\mathrm{GL}_n(K)$ to the nonleading characteristic coefficients of
both the matrix and its inverse. The map is continuous. `proper` proves
properness after restriction along a closed embedding of a group whose image
is diagonal in one fixed basis. `proper_torus` applies this to a closed split
subtorus and an algebraic representation that is a closed embedding.

For a monic characteristic polynomial the Cauchy bound on each root is one
plus the largest norm of a nonleading coefficient, with zero used for the
maximum over an empty set. Thus a compact set of coefficient pairs bounds
each diagonal entry of both matrices in the chosen basis. Changing back to
the original basis puts them in a fixed compact image of a product of closed
balls. The embedding taking an invertible matrix to its matrix and inverse
in the product with the opposite algebra is closed. Pulling back the compact
product along this embedding and the given closed embedding gives a compact
set. The desired preimage is closed inside it by continuity.

For a split subtorus, the closed embedding follows from the point topology
for closed immersions. `SplitTorusGenericWeights.exists_splitTorusDiagonal`
supplies the single basis for all points of the torus.
