# Exponential homomorphism of a noncompact imaginary coroot

Let \(T,U,V\) be a normalized noncompact imaginary root plane of a Cartan
subalgebra, with \(\operatorname{Im}\alpha(T)=1\) and \([U,V]=T\).
The diagonal element of the corresponding complex \(\mathfrak{sl}_2\)
triple is \(H=-2iT\). The module constructs the group homomorphism on
complex points determined by
\[
\lambda(\exp z)=\exp(zH).
\]
The exponential on the right is formed in the complexified ambient
algebra. Its values lie in the complex hull.

`complexExp_sl2_period_of_cartan` proves the period for any diagonal
element \(H\) of an \(\mathfrak{sl}_2\) triple that is a complex multiple
of a real Cartan vector \(T\). Left multiplication by \(T\) is semisimple
over \(\mathbb R\). The proof maps its separable minimal polynomial to
\(\mathbb C\) to obtain a separable annihilating polynomial for the
complexified endomorphism. Scaling gives semisimplicity of left
multiplication by \(H\).

For an eigenvector of \(H\) of weight \(a\), successive applications of
the raising operator give weights \(a+2n\) until the vector vanishes.
Finite dimensionality forces termination, since distinct weights give
linearly independent eigenvectors. From the last nonzero vector, the
\(\mathfrak{sl}_2\) relations and termination of the lowering sequence
give a nonnegative integral highest weight. Thus each starting weight
is integral. The exponential of \(2\pi iH\) acts by \(1\) on each
eigenspace. The eigenspaces span the ambient algebra, so applying this
action to its unit gives \(\exp(2\pi iH)=1\).

The scalar exponential is surjective, with kernel \(2\pi i\mathbb Z\).
The period therefore lets the homomorphism \(z\mapsto\exp(zH)\) descend
to \(\mathbb C^\times\). Coefficient conjugation sends \(H\) to \(-H\),
giving \(\sigma(\lambda(t))=\lambda(\bar t)^{-1}\). Evaluation at
\(t=-1=\exp(\pi i)\) gives \(\lambda(-1)=\exp(2\pi T)\). By
`NoncompactCartanRootCayley` this is the right conjugation cocycle of
the rank-one half-turn.

This construction gives the rank-one exponential and evaluation on
complex points for the coroot in Shelstad, *Orbital integrals, endoscopic
groups and L-indistinguishability for real groups* (1983), §§2.10 and 3.7,
printed pp. 2.23 and 3.19–3.22.
