# The compact trace expansion at fixed spectral labels

`CutExpansion.Statement` relates the semi-finite spectrum of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1 and X.5.3, pp. 1204–1208, to the spectral integrals of
X.7.2–X.7.3, pp. 1230–1233. It derives the expansion on compact cuts
that enters the absolute convergence criterion in `MixedSpectrum`.

Assume `HeightModulation.Statement` and `CutOperator.Statement`. The
adelic discrete model realizes the given semi-finite spectrum with
coefficients \(d_i\), and \(V\) contains the ramified places. For the
almost compact test \(h\), take smooth compact cutoffs \(b_X\) such
that all resulting tests have the same permitted left and right compact
types \(T\) for the full compact subgroup.

`Rows` retains indices with nonzero coefficient, unramified outside
\(V\), for which the character is nonzero on some test of types \(T\).
There is a labelling \(\ell\) of these indices by their infinitesimal and
outside Hecke characters. Every fibre is finite. For each \(X,p\),
the compact test \(b_X(H)h\) modulated by
\(e^{-2\pi i\langle H,p\rangle}\) has the same permitted types.
The sum of its characters with coefficients \(d_i\) in the fibre of
\(j\) is the normalized value of the unmodulated cut at \(j,p\).

Suppose in addition that each retained representation has a family
\(A_i(u)\) satisfying `CutOperator.Uncut`, including the common
finite-dimensional image bound within that representation. Put
\(g_i(u)=d_i\operatorname{tr}(A_i(u))\). The same normalized value is
\[
 \sum_{\ell(i)=j}\int g_i(u)\,\widehat b_X(p-u)\,du .
\]
Identifying \(g_i\) with a product expansion of local terms is a
separate representation-theoretic problem.
