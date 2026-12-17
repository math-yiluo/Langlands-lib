# Trivializing the regular orbit

This is the functorial orbit calculation for Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 3.3.1, p. 42.
The input is a Springer datum with a centralizer family for an affine,
smooth, commutative group \(J\) over the disc. The group \(G\) is
affine, flat and locally of finite presentation, and the spaces of
the action and of invariants are separated over the disc.

`ReferenceRegular` means that every translate of the reference
point \(\gamma\) lands in the specified regular open. `LocalFrames`
means that every section landing in this open has reference frames
fppf locally. To form `regularOrbitIso` one also assumes the frame
torsor theorem `OrbitFrameTorsorStatement` and that the map \(J\to G\)
at \(\gamma\) represents its stabilizer. These hypotheses separate
the orbit calculation from the geometry of a particular Lie algebra.

On the trivial torsor `unitSection` is the orbit map of \(\gamma\)
after pullback. Evaluating at the identity verifies the frame
condition. Its image lies in the regular open by `ReferenceRegular`,
giving `regularUnit`. The map `regularOrbit` twists this point by a
framed \(J\)-torsor.

For any regular object choose a representative and a section. By
`Sections.unique_reduction` and `LocalFrames`, there is a unique
framed \(J\)-torsor class mapping to the representative. The criterion
`Picard.act_unit_iff` identifies these reductions with the preimages
under the orbit map. This proves `regularOrbit_bijective` over each
coefficient algebra. On the underlying Grassmannian the orbit map is
extension of structure group, so its naturality follows from that of
extension. `regularOrbitIso` assembles the bijections into a natural
isomorphism. `regularOrbit_mul` identifies multiplication with twisting
by the action law.
