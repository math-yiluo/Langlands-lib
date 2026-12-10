# Complexification of abelian Cartan subalgebras

For a real Lie subalgebra \(H\subseteq L\), `LieSubalgebra.complexification` is the image of the scalar extension of the inclusion in \(\mathbb C\otimes_{\mathbb R}L\). The map `complexificationOfReal` sends \(x\) to \(1\otimes x\). Since \(1,i\) form a real basis of \(\mathbb C\), each element of the image has the form \(1\otimes u+i\otimes v\) with \(u,v\in H\).

If \(H\) is abelian, the tensor product bracket formula makes the complexification abelian and hence nilpotent. If \(1\otimes u+i\otimes v\) normalizes it, then bracketing with \(1\otimes y\) for \(y\in H\) and applying the real and imaginary coefficient maps shows that \([u,y]\) and \([v,y]\) lie in \(H\). Thus \(u,v\) belong to the real normalizer of \(H\). When \(H\) is a Cartan subalgebra, the real normalizer is \(H\), so the complexification is self-normalizing as well. This gives `isCartanSubalgebra_complexification`.
