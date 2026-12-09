# Polynomial generators of relations between holomorphic germs

Let \(a_i\) be polynomials and \(f_i\) holomorphic germs at \(z\) with
\(\sum_i a_i f_i=0\). Consider \(F(u,w)=\sum_i f_i(u)w_i\) near
\((z,0)\), and let \(I\) be the kernel of the substitution \(w=t a(u)\).
The polynomial relations \(a_jw_i=a_iw_j\) on the quotient by \(I\) show
that \(F\) vanishes there near \((z,0)\) wherever \(a_j\) is nonzero.
If \(a_j\) is a nonzero polynomial, this locus is dense among the points
of the quotient, so continuity extends the local vanishing to all its
points. When all the \(a_i\) vanish identically, the coordinate vectors
give the required relations directly.

The analytic Nullstellensatz gives \(F=\sum_k g_kP_k\) as germs at
\((z,0)\), where \(P_k\in I\) and each \(g_k\) is holomorphic there.
Differentiating along \(w=t e_i\) at \(t=0\) gives the germ identity
\(f_i(u)=\sum_k g_k(u,0)[t]P_k(u,t e_i)\). The terms differentiating
the \(g_k\) vanish since each \(P_k(u,0)=0\). Each tuple of polynomial
coefficients \(([t]P_k(u,t e_i))_i\) is a polynomial relation among the
\(a_i\), and the restrictions \(g_k(u,0)\) are holomorphic. This is the
finite relation decomposition used in the equational criterion for
flatness.
