# Proof of closure under translated squares

`Langlands.Stabilization.Ordinary.Spectral.normOneSquare` proves
`Langlands.Stabilization.Ordinary.Spectral.NormOneSquareStatement`. See
[NormOneSquare](NormOneSquare.md) for the statement and its source in Arthur,
*A stable trace formula* III, §9. The proof follows the argument sketched
there. Write \(H\) for the norm-one subgroup `normOneSubgroup F G` of
\(A=G(\mathbb A_F)\), and \(m\) for the Haar measure on \(H\).

## The ambient function

Let \(f\in\) `D.normOne` be the restriction to \(H\) of an ordinary Hecke test
\(\varphi\) on \(A\), and let \(g\in H\). The proof defines, for every \(x\in A\),

\[
 \psi(x)=\int_H \overline{\varphi(y)}\,\varphi(g^{-1}yx)\,dm(y).
\]

As a compactly supported continuous function on \(A\), \(\psi\) is
`Langlands.Analysis.compactlySupportedLeftTranslateAverage` for the weight
\(\bar f\) on \(H\), the map \(y\mapsto y^{-1}g\) from \(H\) to \(A\), and the
function \(\varphi\) with compact support. This gives continuity and compact
support of \(\psi\). For \(x\in H\), \(\psi(x)\) is the value at \(x\) of
`translatedSquare m f g` (`translatedSquare_apply`), so the translated square
is the restriction of \(\psi\) to \(H\). It remains to
show that \(\psi\) lies in the ordinary Hecke space `D.ordinary.space`. Its
bound keeps the finite level \(L_b\) of the bound of \(\varphi\) and replaces
the archimedean coefficient space \(W\) by \(W+\overline W\), where
\(\overline W\) is `NormOneSquareProof.conjSubmodule W`, the space of complex
conjugates of the functions in \(W\).

## Finite-dimensional coefficient spaces

`NormOneSquareProof.integral_mul_mem` shows: if \(W\) is a finite-dimensional
space of functions on a set \(K\), \(s\) is continuous with compact support,
each \(t(y)\) lies in \(W\), and each \(y\mapsto t(y)(k)\) is continuous, then
\(k\mapsto\int s(y)\,t(y)(k)\,d\eta(y)\) lies in \(W\). The proof expands
\(t(y)\) in a basis of \(W\). The coordinate functions are continuous linear
functionals on a finite-dimensional space, so the integral is a finite linear
combination of the basis vectors. The space \(\overline W\) is again
finite-dimensional, as the image of \(W\) under conjugation.

## Change of variables by compact elements

`NormOneSquareProof.integral_mul_right_of_compact` shows that
\(\int_H\Phi(yc)\,dm(y)=\int_H\Phi(y)\,dm(y)\) whenever \(c\in H\) lies in a
compact subgroup \(K\) of \(A\). The preimage of \(K\) in \(H\) is a compact
subgroup, because \(H\) is closed. A Haar measure is right invariant under a
compact subgroup (`Langlands.CompactFactorization.map_mul_right_eq_self_of_mem`).
The images of the archimedean compact group `D.K` under `ofInfinite` and of
the finite compact group `D.Kf` under `ofFinite` are compact subgroups of
\(A\). Hence they lie in \(H\) by `compactSubgroup_le_normOneSubgroup`.

## The type bounds and levels

Let \(k\) range over `D.K`, and write \(k\) also for its image in \(A\).

* Right type. \(\psi(xk)=\int_H\overline{\varphi(y)}\,\varphi((g^{-1}yx)k)\,dm(y)\).
  For each \(y\), the function \(k\mapsto\varphi((g^{-1}yx)k)\) lies in \(W\) by
  the right type bound of \(\varphi\). The weight \(\bar\varphi\) on \(H\) has
  compact support, so `integral_mul_mem` puts \(k\mapsto\psi(xk)\) in \(W\).
* Left type. Substituting \(y\mapsto yk\) gives
  \(\psi(k^{-1}x)=\int_H\varphi(g^{-1}yx)\,\overline{\varphi(yk)}\,dm(y)\). For
  each \(y\), \(k\mapsto\overline{\varphi(yk)}\) lies in \(\overline W\), again by
  the right type bound of \(\varphi\). The function \(y\mapsto\varphi(g^{-1}yx)\)
  has compact support on the closed subgroup \(H\). So \(k\mapsto\psi(k^{-1}x)\)
  lies in \(\overline W\).
* Right level. For \(l\in L_b\), right invariance of \(\varphi\) gives
  \(\psi(xl)=\psi(x)\) directly.
* Left level. For \(l\in L_b\subseteq\) `D.Kf`, right invariance of
  \(\varphi\) gives \(\overline{\varphi(y)}=\overline{\varphi(yl)}\). Thus
  \(\psi(lx)\) is the integral of \(y\mapsto\Phi(yl)\) for
  \(\Phi(y)=\overline{\varphi(y)}\varphi(g^{-1}yx)\), and the change of variables
  gives \(\psi(lx)=\psi(x)\).

The central-character condition is trivial, because the ordinary data have
trivial central subgroup. The support condition holds with the compact set
`tsupport ψ`.

## Smoothness

Right invariance of \(\psi\) under an open subgroup of \(G(\mathbb A_f)\)
follows from that of \(\varphi\), as for the right level. For smoothness of the
infinite slices, `NormOneSquareProof.functionInfiniteSlice_integral_mem`
treats integrals \(x\mapsto\int w(y)\,\varphi(u(y)x)\,d\eta(y)\). Here \(w\) is
continuous with compact support and \(u\) is continuous. Write \(u(y)\) as the
pair of its infinite part \(u_\infty(y)\) and its finite part \(u_f(y)\). The
slices of \(\varphi\) are smooth, and \(\varphi\) is left invariant under an open
subgroup \(L\) of \(G(\mathbb A_f)\). Here \(L\) is the finite level \(L_b\),
by the left level bound of \(\varphi\).

The map \(y\mapsto u_f(y)^{-1}L\) into the discrete quotient
\(G(\mathbb A_f)/L\) is continuous. It therefore takes only finitely many
values on the compact support of \(w\), and each fibre is open and closed.
Choose a representative \(r_q\) of each coset \(q\). On the fibre of \(q\),
\(u_f(y)r_q\in L\), so left invariance gives

\[
 \varphi(u(y)\cdot(a,b))=\varphi\bigl(u_\infty(y)a,\ r_q^{-1}b\bigr).
\]

The slice of the integral at \(b\) is thus a finite sum of integrals
\(a\mapsto\int w_q(y)\,\Phi_q(u_\infty(y)a)\,d\eta(y)\). Here \(w_q\) is \(w\)
times the indicator of the fibre of \(q\), and \(\Phi_q\) is the slice of
\(\varphi\) at \(r_q^{-1}b\).

`NormOneSquareProof.integral_mul_mem_infinitePlotSmooth` proves that each
such integral is smooth. It restricts the integral to the compact support of
the weight. It then applies
`Langlands.Analysis.CompactManifoldVectorIntegral.contMDiff_weightedIntegral`
to the smooth function \((a,h)\mapsto\Phi_q(ha)\) on the product of the infinite
adelic group with itself. Smoothness in this sense is membership in
`InfinitePlotSmoothFunctions` by
`Langlands.Global.InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff`.
Applied with \(w=\bar f\) and \(u(y)=g^{-1}y\), this gives the smooth slices of
\(\psi\).
