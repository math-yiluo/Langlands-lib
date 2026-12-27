# Extending the simple root scalars

`Langlands.Endoscopy.Tempered.CorootScalingStatement` supplies the Weyl and Galois properties of the scalars \(b_\alpha=\beta(X_\alpha,X_{-\alpha})\) used in the proof of AGIKMS, Appendix D, Lemma D.3.1 (pp. 186–187). The formulation uses an arbitrary characteristic-zero field and a split pinning.

Let β be a bilinear form satisfying \(\beta([h,x],y)=\beta(h,[x,y])\). Write \(H_i\) for the tangent vector of coroot \(i\). For each simple root, choose an opposite vector \(y_i\) whose bracket with the pinned vector \(X_i\) is \(H_i\). Assume \(\beta(X_i,y_i)\ne 0\) for these pairs.

There are units \(b_i\) for all roots agreeing with the prescribed simple pairings and satisfying

\[
b_i=\tfrac12\beta(H_i,H_i)=\beta(e,f)
\]

for every pair of opposite weight vectors of weights \(\alpha_i,-\alpha_i\) with \([e,f]=H_i\). The family is invariant under the Weyl group. If a based root datum automorphism and field automorphism act compatibly on the simple pairings, they act compatibly on the entire family. In particular this tests equivariance one Galois element at a time.
