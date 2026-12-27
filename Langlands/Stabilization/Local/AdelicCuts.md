# Adelic tests cut out by height

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.1, pp. 1226–1227, multiply the almost compact Levi test by
a compact function of the height equal to one at the height in question.
The test and its zero coefficient occur in X.7.2, pp. 1228–1230.
`AdelicCuts.Statement` gives a sufficient condition for this construction
in the adelic chart. The normalized discrete coefficient uses the
external phase of X.5.1, p. 1206.

For an adelic discrete model $P$ with height $H$, take compact adelic
tests $v_i$ vanishing off $H^{-1}(s_i)$. Assume the sets $s_i$ are
locally finite in the height space. Set $u(a)=\sum_i v_i(a)$, a
pointwise finite sum. For every smooth compactly supported $b$, the
function
$$
 b(H(a))u(a)=b(H(a))\sum_{i\in T_b}v_i(a),\qquad
 T_b=\{i:s_i\cap\operatorname{tsupp}(b)\ne\varnothing\},
$$
is an adelic test. The finite set uses the closed support of $b$.
The test is smooth at infinity and finite under both compact actions
there. Whenever all $v_i$ have the unit outside a common finite set
for given levels, the cut has this property at the same levels.

The conclusion includes a `LeviPeak.Cut` with underlying function $u$
and smooth cutoffs $b_X$ equal to one at $X$. Given `HeightFibre.Statement`
and the counted spectra of the ambient action and the inducing sources,
for every pair $j$ of infinitesimal and outside characters one has
$$
 \operatorname{height}(u,j,X)=
 \sum_{i:X\in s_i} P.\operatorname{atHeight}(K,V,j_1,j_2,v_i,X).
$$
The finite set on the right is independent of $j,K,V$. This conclusion
is at a fixed height. Interchanging an infinite sum with the Fourier
integral requires additional estimates.
