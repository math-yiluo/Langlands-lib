# The auxiliary sequence over the formal disc

`Langlands.Ngo.Local.AuxiliaryGroupSequenceStatement` formulates the
centralizer sequence in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.9, pp. 51–52, using the cameral descriptions of §2.4.
Work over a field \(K\) in good characteristic. For the original datum
and its connected-centre enlargement take smooth affine commutative group
schemes over the respective characteristic bases, with identifications
of their affine points with the corresponding root functors. Pull back
along an arc \(a\) and its composite with the base map induced by
restriction of characters.

Write \(H,G\) for these pullbacks and \(Q\) for the original root lattice.
The statement gives group scheme homomorphisms over \(K[[t]]\)
\[
 H \xrightarrow{j} G \xrightarrow{p} D(Q).
\]
Here \(j\) is a monomorphism over the disc, \(p\) is smooth and surjective,
and the target is a split torus. On every scheme test the image of \(j\)
is the kernel of \(p\).

On every affine test, the cover rings are identified by the map induced
by \((q,x)\mapsto q+x\) on toral characters and the identity on test
scalars. In these coordinates \(j\) acts by precomposing evaluations
with that character map. Evaluation at \((q,-q)\) gives the pullback of
the character value of \(p\) at \(q\). These formulas fix the maps used
for the comparison of local Picard groups.
