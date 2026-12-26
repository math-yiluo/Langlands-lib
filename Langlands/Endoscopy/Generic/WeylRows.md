# Ordinary endoscopic Fourier rows

`WeylRowsStatement` is a conditional step towards the Fourier transfer
used in AGIKMS, *Local Intertwining Relations and Co-tempered A-packets
of Classical Groups*, Appendix D.3, pp. 184–185. It connects
`LieKernel.OrdinaryComparison` to `RowKernel` by a change of variables
in the two Weyl expansions. The pointwise comparison and the measure
identities are hypotheses.

Let \(P,Q\) be kernels on the rational Lie algebras of two affine
group schemes \(G,H\) locally of finite type over a nonarchimedean
local field of characteristic zero. Both satisfy `Kernel.IsKernel`.
Use `LieTrace.OrdinaryRow` for the specified relation and factor
\(\Delta\). At \(r=(y,X,Y)\) the ordinary rows are
\[
 A_r(f)=\sum_{x\in X}\Delta(y,x)J_P(x,f),\qquad
 B_r(g)=\sum_{v\in Y}J_Q(v,g).
\]
Here \(X\) presents the image fibre and \(Y\) the stable class of
\(y\), modulo rational conjugacy. The \(J\)'s contain the square root
discriminants. The statement allows the tests to come from other
spaces by linear maps that realize these row values and intertwine
the specified transforms with `P.hat` and `Q.hat`.

## Measure hypotheses

`Reverse` at regular \(z\) presents the full reverse fibre \(Z_z\)
modulo rational conjugacy, and for each \(v\in Z_z\) presents its
stable class. Let \(n_v\) count the rational classes in the latter.
A `RegularWeight` \(b\) is locally constant at regular elements,
constant between stably conjugate regular elements and bounded on
every compact set.

Fix Cartan transversals on both sides and a measured parameter space
\((\Omega,m)\) with rows \(p(w)\) and associated points \(y_w\).
`Disintegration` gives two rules for every such \(b\). Whenever
the indicated Weyl sum exists with integrable summands, it gives
the indicated absolutely convergent integral.

* On \(G\), sum the function `reverseSum` given on regular \(z\) by
  \[
  J_P(z,f)\sum_{v\in Z_z} n_v^{-1}\Delta(v,z)b(v)
  \]
  and zero elsewhere. Its Weyl sum must equal
  \(\int b(y_w)A_{p(w)}(f)\,dm(w)\).
* On \(H\), the Weyl sum of \(J_Q(v,g)b(v)\) must equal
  \(\int b(y_w)B_{p(w)}(g)\,dm(w)\).

These are identities of ordinary orbital integrals against weights.
They require the same parameter measure on the two sides.

## Fourier conclusion

All row representatives and the points \(y_w\) must be regular,
and \(w\mapsto y_w\) continuous. Assume that
\(b_r(v)=\sum_{a\in Y}\widehat i_Q(a,v)\) is stable on the regular
locus, and each kernel function with regular first argument is
bounded on compact sets in its second argument. Then
\(\gamma=P.\mathrm{gamma}/Q.\mathrm{gamma}\) is nonzero, and
`RowKernel` holds with \(k_r(w)=b_r(y_w)\).
In particular the source Fourier evaluation multiplied by
\(\gamma\) and the target Fourier evaluation both expand against
this locally constant kernel and their respective ordinary rows.
