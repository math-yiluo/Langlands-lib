# A band majorant for translated Levi coefficients

`AdelicTranslatedLeviBandMajorantStatement` gives a uniform bound for the
product of a parabolic weight and the squared norm of a shifted Levi
coefficient. The setting is a number field \(F\), an affine group scheme
\(G\) locally of finite type over \(F\) with a standard parabolic family, a
standard index giving the parabolic \(P=MU\), a subgroup \(K\) of
\(G(\mathbb A_F)\) and a matrix representation \(\rho\) of \(G\) on
\(F^N\). The statement assumes that \(N>0\) and that \(K\) is compact.
The weight is rationally invariant on the left under \(P(F)\) and bounded
by a constant times a nonnegative power of the ambient adelic height of
\(\rho\). The coefficient \(\psi\) on \(M(\mathbb A_F)\) is left invariant
under \(M(F)\) and rapidly decreasing on norm-one representatives in the
restriction of \(\rho\) to \(M\). For compact sets \(C\) of relative split
points and \(D\) of norm-one Levi shifts, the conclusion is a constant
\(T\) with
\[
  w(u\,m_0\,a(b)\,k)\,|\psi(m_0t)|^2\le T
\]
for all \(u\in U(\mathbb A_F)\), norm-one \(m_0\), \(b\in C\), \(k\in K\)
and \(t\in D\), where \(a(b)\) is the relative split point of \(b\).

Compactness of \(K\) cannot be dropped. For \(\mathrm{GL}_2\) over
\(\mathbb Q\) with the upper triangular parabolic and its standard
representation, take \(w(g)=\prod_v\max(|g_{21}|_v,|g_{22}|_v)\) and
\(\psi=1\). With all other variables equal to the identity, the element
equal to \(\mathrm{diag}(s^{-1},s)\) at the real place and to the identity
at the finite places gives the value \(s\), which is unbounded.

The proof applies the rapid decay estimate to the shifted Levi class and
uses the same rational point to change representatives in the unshifted
class. The radical representative can then be chosen in a fixed compact
set after this Levi change. This preserves the weight because the change
is by left rational parabolic points. Submultiplicativity of the
ambient height bounds the new height by the height of the shifted Levi
representative times a constant obtained from the compact factors: the
radical representatives, the relative split points of \(C\) times the
compact subgroup \(K\), and the inverse Levi shifts from \(D\). Choosing an integer decay exponent at
least as large as the weight exponent gives the uniform bound.
