# Specialization of radical quotients and intermediate caps

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 7.7.5 and the continuation of the proof of 7.7.4 (p. 130), uses the polarization of §7.1.4 to split the abelian part after specialization. `RadicalLocalCapsStatement` isolates the part of this argument that uses a pairing on a single coefficient sheaf.

Let \(T=\mathcal H^{-1}(H)\) for a bounded constructible complex on a scheme with Noetherian underlying space. Fix an alternating coefficient pairing on \(T\) and surjections \(q:T_x\to V\) and \(r:T_y\to W\) of geometric stalks whose kernels are its respective radicals. Let \(\Gamma\) act through a homomorphism to the residue Galois group at \(y\). Assume a transport of geometric germs \(\sigma\) from \(x\) to \(y\) whose image is fixed by this action on every coefficient sheaf.

Both projections are polarized residue quotients. The action at \(y\) descends uniquely to \(W\). The map \(q\) has a section, and for **every** linear section \(\beta\), the composite \(r\sigma_T\beta\) embeds \(V\) as a pointwise fixed subspace of \(W\) with a \(\Gamma\)-stable complement.

For a family of perverse sheaves with exterior algebra actions on the rows at \(x\) and a specified row at \(y\), assume `HasIntermediateCaps` for this composite and the restricted residue representation on that row. Then `HasLocalTateCaps` holds with the original projections. This implication supplies the finite dimensional coordinates and splitting. It retains the intermediate extension and cap compatibility as hypotheses.
