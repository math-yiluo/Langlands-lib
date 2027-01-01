# The bracket and exponential in matrix coordinates

Let \(F\) be a nonarchimedean local field of characteristic zero, \(G\)
an affine group scheme locally of finite type over \(F\), and \(\rho\)
a representation on a finite matrix index set \(I\). Suppose that
\(\rho\) and its differential induce a continuous group equivalence
\(b:G(F)\simeq H\) and a continuous linear equivalence
\(L:\mathfrak g(F)\simeq Z\), with \(H\) a subgroup of the invertible
matrices and \(Z\) a linear subspace of the matrix algebra.

`Langlands.Endoscopy.Tempered.MatrixExponentialCoordinatesStatement`
asserts
\[
 L([y,z])=L(y)L(z)-L(z)L(y),\qquad
 \operatorname{IsLieExponential}(G,y,g)\ \Longrightarrow\
 b(g)=\exp(L(y))
\]
as matrix equalities. The second formula holds on the entire rational
exponential graph defined by series in the algebraic representations.

For a partial homeomorphism \(u\) representing that graph on its open
source containing zero, there is a partial homeomorphism \(e:Z\to H\)
with source \(L(\operatorname{source}(u))\), \(e(0)=1\) and
\(e(z)=\exp z\) on the source. The underlying maps obey
\(b\circ u=e\circ L\) everywhere. More generally, if \(v\) satisfies the
graph condition near zero and \(e\) is any partial homeomorphism given
by the matrix exponential on a source containing zero, then
\(b\circ v=e\circ L\) near zero.

This derived result relates the exponential coordinates in the
character expansion of AGIKMS, Appendix D.4, pp. 188–189, to those of
matrix orbital integral and Whittaker calculations. It uses the
representation definition of the rational exponential and the
commutator formula for the differential.
