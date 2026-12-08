# Diagonal factors that move an integral vector into an ideal

This file contains two elementary facts used in the local-field step of the
Hilbert–Mumford argument.

## Diagonal factors

`exists_mem_ideal_of_mulVec_diagonal`: let \(R\) be a commutative ring, \(A\)
a commutative \(R\)-algebra, \(I\subseteq R\) an ideal, \(P\in GL_n(R)\),
\(d\in A^n\) and \(u\in R^n\). Suppose every coordinate of
\(P\,\mathrm{diag}(d)\,u\) (computed in \(A\)) is the image of an element of
\(I\). Then \(d_j\) is the image of an element of \(I\) for every \(j\) with
\(u_j\) a unit of \(R\).

Proof: applying \(P^{-1}\) shows that \(d_j u_j\) is the image of
\(z_j=(P^{-1}y)_j\in I\), where \(y\) lists the given elements of \(I\). If
\(u_j\) is a unit, \(d_j\) is the image of \(z_j u_j^{-1}\in I\).

In the application \(R=\mathcal O_F\) is the ring of integers of a local
field \(F\), \(A=F\), \(I\) is the maximal ideal, \(P=A_1B^{-1}\) for an
integral matrix \(A_1\) and a constant basis change \(B\), and
\(u=BA_2v\) for an integral matrix \(A_2\).

## The order on a local field

`localFieldOrder F` is the homomorphism \(F^\times\to\mathbb Z\), written
multiplicatively, obtained from the valuation of the nonarchimedean local
field \(F\). It uses Mathlib's order isomorphism
`IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt` from the value group
to \(\mathbb Z^{m0}\) and then inverts the result. With this normalization,
`one_le_localFieldOrder` shows that a nonzero element of the maximal ideal
of \(\mathcal O_F\) has order at least \(1\). Its proof uses Mathlib's
`Valuation.Integer.not_isUnit_iff_valuation_lt_one`: a non-unit of the
valuation ring has valuation less than one.
