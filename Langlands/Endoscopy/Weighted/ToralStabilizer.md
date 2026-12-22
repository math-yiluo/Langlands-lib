# Centralizers under simultaneous diagonalization

`LocalLevi.JointDiagonalization` asks for two regular toral parameters
\(X,Y\) and a single geometric Levi point \(m\) taking the two rational
vectors \(x,y\) to the corresponding pinned diagonal vectors.
The centralizer subgroup functors of \(x\) and \(y\) then coincide in
the Levi. The same holds for their images in the ambient group.
In particular the geometric Levi isotropy groups and the rational
ambient stabilizers are equal.

For the general comparison `FullToralCentralizer.eq_of_common`, extend
scalars to the field over which the conjugator is given. The two
centralizers after conjugation are represented by the same inclusion,
so both equal its range. Pull back through the same inner automorphism.
Compatibility of the adjoint action and the Lie kernel with scalar
extension identifies the resulting functors with the two base changes
of the original centralizers. Both original functors are representable.
Faithfully flat descent therefore reflects their equality.

For a local Levi, regularity and the Weyl order hypothesis make the
full centralizer of each diagonal vector the pinned torus. For the
ambient group the commuting square of torus inclusions transports
the tangent vector to the ambient pinned torus. Evaluation on the
character lattice shows it still has the prescribed coordinates.
The ambient regularity test applies with the image of \(m\), so the
general comparison applies a second time. Evaluating the resulting
centralizers on geometric points and on rational sections gives the
two stabilizer identities.
