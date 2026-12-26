# Restricting smooth theta quotients

`primeFaceWeight` proves `PrimeFaceWeightStatement`. Write \(v_i\) for the
simple roots of the chamber \(P\) in \(a\), \(J_K\) for the indices
vanishing on the face \(K\), and \(V(J)\) for the Gram volume of the
subfamily indexed by \(J\). With \(I\) the entire index set, define
\[
 W(P,K)(\Lambda)=\frac{V(J_K)}{V(I)}
     \prod_{i\notin J_K}\mathrm i\Lambda(v_i).
\]
Each factor \(\mathrm i\Lambda(v_i)\) is linear in \(\Lambda\), so
\(W(P,K)\) is smooth, and it vanishes whenever \(\Lambda(v_i)=0\) for some
\(i\notin J_K\).
The Levi simple roots are indexed by \(J_K\) by `theta_inter_leviRoots`.
Splitting the product over \(I\) and using independence of the vanishing
roots proves \(\theta_P=\theta_P^K W(P,K)\). For \(K=P\) the relative
theta is the empty product with unit volume.

## Projection to a face

First evaluate \(W(P,Q)\) on the spectral subspace attached to \(Q\).
Write \(b\) for its face space, \(\Lambda|_b\) for the restriction of
\(\Lambda\) to \(b\) (`restrictParam`), \(\Lambda_Q\) for its extension
to \(a\) through the orthogonal projection onto \(b\) (`paramProj`), and
\(U\) for the span of the roots with indices in \(J_Q\). Then \(b=a\cap U^\perp\). Removing the projection
onto \(U\) from the remaining simple roots gives their projections to
\(b\). The Gram volume formula for a basis followed by additional vectors
factors \(V(I)\) as \(V(J_Q)\) times the volume of these projections.
In particular they are independent.

To identify their image, choose a regular ambient chamber having a defining
point of \(P\) in its closure. A defining point of \(Q\) also lies in the
closure by inclusion of positive root sets. Apply
`simpleRoots_posSet_eq_image` at both points. Among ambient simple roots
nonzero at the first point, precisely those nonzero at the second point
survive the second projection. Nested projections agree with direct
projection, giving a bijection to the simple roots of \(Q\) in \(b\).
Reindexing the theta product along this bijection proves
\(W(P,Q)(\Lambda_Q)=\theta_Q(\Lambda|_b)\).

## Restriction through an intermediate face

Let \(K\subseteq Q\subseteq P\) and \(T=M_K\) be the Levi root set.
The Levi root set of \(Q\cap T\) inside \(T\) is \(M_Q\), so its face
space is still \(b\). Apply the theta factorization to the pairs
\((P,Q)\), \((P,K)\) and \((P\cap T,Q\cap T)\). Cancelling the common
factor \(\theta_P^Q\) gives
\[
 W(P,Q)= W(P\cap T,Q\cap T) W(P,K).
\]
The cancellation first holds off finitely many proper hyperplanes, hence
everywhere by continuity. The preceding projection identity on the left
and on the first factor on the right gives the desired restriction.
