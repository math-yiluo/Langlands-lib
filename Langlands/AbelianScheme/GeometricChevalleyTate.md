# The Tate sequence of a geometric Chevalley quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.1.4
(pp. 111–112), uses the Tate sequence of the identity component at a
geometric point to describe the radical of a polarization. Lemma 7.7.5
(p. 130) uses a linear lift from the abelian quotient. This statement
combines the sequence with the dimensions used in the amplitude bound
of Proposition 7.3.2 (p. 116).

Let \(k\) be algebraically closed and \(\ell\) a prime nonzero in \(k\).
For a commutative group scheme \(H/k\), `CommGroupScheme.TateSpace`
is the vector space
\[
  V(H)=\overline{\mathbf Q}_\ell\otimes_{\mathbf Q_\ell}
   \left(\mathbf Q_\ell\otimes_{\mathbf Z_\ell}
          \varprojlim_n H(k)[\ell^n]\right).
\]
The test object for sections is the identity of \(\operatorname{Spec} k\).
The transition maps are multiplication by \(\ell\).
`CommGroupScheme.tateSpaceMap` extends the induced map on these systems
by scalars.

In `Langlands.AbelianScheme.GeometricChevalleyTateStatement`, \(G\) is
smooth connected of dimension \(d\), and \(q:G\to A\) is a smooth
surjection onto an abelian variety of dimension \(a\) with smooth
connected affine scheme-theoretic kernel \(R\). The statement asserts
that the induced sequence
\[
  0\longrightarrow V(R)\longrightarrow V(G)
    \xrightarrow{V(q)}V(A)\longrightarrow 0
\]
is short exact, that \(V(q)\) has a linear right inverse, and that
all three terms are finite dimensional with
\(\dim V(G)\le d+a\) and \(\dim V(A)=2a\).
The dimension assertions are the scalar extensions of the commutative
Chevalley rank bound and the abelian Tate rank formula. The splitting
asserted here carries no equivariance condition. Identification with
the stalks of the cohomological Tate sheaf is separate.
