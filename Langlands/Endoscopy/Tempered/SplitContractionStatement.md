# Growth and contraction along the principal torus

Let \(G\) be the split symplectic or split odd special orthogonal matrix
group over a complete nontrivially normed ultrametric field of
characteristic zero. Use the entrywise maximum norm on its Lie algebra.
Take a compact open additive subgroup \(L\), an exponential chart \(e\)
at zero and a principal torus homomorphism \(a\) as in `PrincipalAction`.
Assume the two triangular membership criteria of `SplitDirectionsStatement`
on one neighborhood for all torus parameters.

`SplitContractionStatement` gives \(s\in F^\times\) with \(|s|<1\),
\(\delta>0\) and \(C\ge1\). The sequence \(t_k=s^k\) tends to zero.
For every nonzero \(t\), the closed balls about zero of radii
\(\delta |t|\) and \(C|t|\) respectively lie inside and contain \(tL\).
Consider any sequence of open subgroups which eventually satisfy
\[
  K_k=a(t_k)e(t_kL)a(t_k)^{-1}.
\]
For the upper unipotent group \(U\) and the opposite Borel \(P\),
eventually \(K_k\cap U\) increases and \(K_k\cap P\) decreases. Every
element of \(U\) belongs to all sufficiently late \(K_k\), and
\(K_k\cap P\) eventually lies in any given open subgroup of \(G\).
Moreover, eventually every \(u\in K_{k+1}\cap U\) has the form
\[
  a(t_k)e(M)a(t_k)^{-1}
  \qquad(M\text{ strictly upper triangular},\quad \|M\|\le C|t_k|).
\]

These are the geometric estimates needed for the compact Whittaker types
in the regular coefficient argument of AGIKMS, Appendix D.4. They use the
conjugated exponential subgroups of Varma, Lemmas 5–6. The subgroup
property itself is a separate input to this result.
