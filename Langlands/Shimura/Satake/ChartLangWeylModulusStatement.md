# Weyl change of the regular diagonal Lang modulus

The \(E\)-algebra structure on \(A\) is induced by the tower \(E\to K\to A\).

`ChartLangWeylModulusStatement c hp` takes a standard unramified chart `c` of the unitary similitude group at the rational prime \(p\), with matrix size \(n\), and the hypothesis `hp` that \(p\) is unramified in \(K\). Write \(F=\mathbb{Q}_p\). The statement quantifies over a local cocharacter `m : localCocharacters E K p n`, a local Weyl element `s : localWeylGroup E K p n`, two points `t t' : c.torus` of the diagonal torus of the chart in the similitude group (so their multipliers need not be \(1\)), and entries \(a_{w,i}\in F^\times\) for the places \(w\) of \(K\) above \(p\) and \(i\) in `Fin n`. It assumes the following.

* The chart coordinates of `t` at each place \(w\) form the diagonal matrix with entries \(a_{w,1},\dots,a_{w,n}\), embedded in \(K_w\) (`HasChartDiagonal c t a`).
* The chart coordinates of `t'` at each place \(w\) form the diagonal matrix whose \(i\)-th entry is \(a_{w,s_w^{-1}(i)}\), so the entries of `t` are permuted by the component \(s_w\) of `s`.
* The entries \(a_{w,1},\dots,a_{w,n}\) are pairwise distinct at each place \(w\).
* The valuation of \(a_{w,i}\) in \(F\) is `exp (-m.1.1 w i)`, that is, \(a_{w,i}\) has \(p\)-adic order \(m_{w,i}\).

It then asserts that there are families `D` and `D'` of \(F\)-linear automorphisms of the skew height blocks `chartSkewHeight c d` with the following properties.

* `D d` acts by \(X\mapsto X-t^{-1}Xt\) and `D' d` acts by \(X\mapsto X-t'^{-1}Xt'\). These are the linear parts of the unipotent Lang maps at `t` and `t'`, as in `ChartLangModulusStatement`.
* `chartBlocksModulus c D'` equals \(\sqrt{p}^{\,e}\) times `chartBlocksModulus c D`, where \(\sqrt{p}\) is the positive real square root of `residuePrime p` and \(e=\) `weylExponent s m` \(=\sum_w\sum_j f_w\,(j-s_w(j))\,m_{w,j}\), with \(f_w\) the inertia degree of \(w\). The exponent \(e\) is an integer and may be negative.

Here `chartBlocksModulus c D` is the product over the blocks of the Haar modulus of the determinant of `D d`.

This is the Weyl change of the determinant factor in Cartier's orbital integral argument for the Satake transform. There, the orbital integral formula (21) carries the factor \(D(m)=\Delta(m)\delta(m)^{-1/2}\), and its Weyl invariance (23) is used in step (B) of the proof of Theorem 4.1 (printed p. 147). The statement follows from `ChartLangModulusStatement`. The squared modulus there is a product of the factors \(\lvert 1-a_{w,j}/a_{w,i}\rvert_F^{\,f_w}\) over pairs \(i<j\). Writing \(1-a_{w,j}/a_{w,i}=(a_{w,i}-a_{w,j})/a_{w,i}\), the product of the numerators \(\lvert a_{w,i}-a_{w,j}\rvert\) is unchanged when the entries are permuted. Only the diagonal denominators change, and their ratio gives the stated power of \(\sqrt{p}\).

## Reference

P. Cartier, “Representations of p-adic groups: a survey,” in *Automorphic Forms, Representations and L-functions*, Proceedings of Symposia in Pure Mathematics 33, Part 1, 1979, §4.2, proof of Theorem 4.1, step (B), p. 147.
