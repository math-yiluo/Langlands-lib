# The Rosati-symmetric quotient with a single contributing pair

`Langlands.Algebra.RosatiSymmetric.finrank_cotangent_of_pair` computes the
dimension of `Cotangent ρ` for an action on a finite-dimensional vector
space \(V\) over a characteristic-zero field \(K\). The acting algebra
\(A\) is central simple of dimension \(n^2\) over a subfield \(F\) of
\(K\). The projectors \(P,Q\) commute with the action and have images
of dimensions \(n\) and \(nm\), with \(QP=0\). The scalar actions of \(F\)
on \(PV\) and of \(F\) composed with the involution on \(QV\) must
agree with the given map \(F\to K\).

## Restriction to the two images

`homEquivForms` identifies the dual of the quotient with the symmetric
bilinear forms satisfying the balance identity
\(b(\rho(a)x,y)=b(x,\rho(a^\star)y)\). The hypotheses give two
adjoint identities for every such form. The adjoints of \(P\) in
these identities are \(Q\) and \(1-P\), respectively. Idempotence
of \(P\), symmetry and the two identities give

\[
b(x,y)=b(Px,Qy)+b(Py,Qx).
\]

Restriction to \(PV\times QV\) identifies the forms with intertwiners
from \(PV\) to \((QV)^\vee\), where \(a\) acts on the latter by
precomposition with \(\rho(a^\star)\). The inverse extends the
restricted form by the displayed formula. Both projectors commute with
the action, so this extension is balanced. Its second summand vanishes
on \(PV\times QV\) by \(QP=0\).

## Dimension of the intertwiners

The scalar conditions make the two representations \(F\)-linear.
They extend to \(K\otimes_F A\) and have the same intertwiners after
extension. Central simplicity after scalar extension makes its action
on \(PV\) injective. Since both \(K\otimes_F A\) and
\(\operatorname{End}_K(PV)\) have dimension \(n^2\), this action
identifies the two algebras.

Choose a basis \(u_0,\dots,u_{n-1}\) of \(PV\) and let \(E_{ij}\)
be its matrix units. The images of the diagonal matrix units acting
on \((QV)^\vee\) have equal traces by cyclicity of trace applied to
\(E_{i0}E_{0i}\) and \(E_{0i}E_{i0}\). They sum to the identity
of trace \(nm\), so the image of \(E_{00}\) has rank \(m\).
Evaluation at \(u_0\) identifies the intertwiner space with that image.
For a vector \(w\) in the image the inverse sends \(u_i\) to
\(E_{i0}w\). Hence the space of balanced forms and the quotient
both have dimension \(m\).

The quotient is the symmetric and involution-balanced quotient used
in Lan's rank calculation. The argument here computes the contribution
of a pair when the first image has a single copy of the simple module.
See Kai-Wen Lan, *Arithmetic compactifications of PEL-type Shimura
varieties*, thesis revision of 14 March 2021, equation (2.2.4.11)
and Corollaries 2.2.4.10 and 2.2.4.12, printed pp. 159–160
(PDF pp. 187–188), `lan-2008-pel-thesis-revision-2021`.
[Revised thesis](https://www.kwlan.org/articles/cpt-PEL-type-thesis-revision.pdf)
