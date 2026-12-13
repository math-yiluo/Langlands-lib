# Approximate minimizers from failure of a polynomial lower bound

For real functions \(E,Q\) on a set, `RayleighMinimizers` consists of points
\(x_n\) and positive weights \(a_n,t_n\) such that \(a_n\to 0\),
\(a_n E(x_n)=1\), \(t_n Q(x_n)\to 0\), and for every \(y\)
\[
1\le t_n Q(x_n)+a_n E(y)+t_n Q(y).
\]
Thus the weighted sum at \(x_n\) is within \(2t_n Q(x_n)\) of its infimum.

`nonempty_rayleighMinimizers` gives an elementary selection argument for
use with energy and squared test norms on unit eigenvectors. Suppose
\(E\ge 1\) and \(Q\) is uniformly bounded below by a positive constant on
each set of bounded energy. Assume no \(E^m Q\) has a uniform positive
lower bound for a natural number \(m\).

Fix \(B=n\) and \(\varepsilon=1/(n+1)\). Choose \(m\) with
\((1-\varepsilon)^m<\varepsilon\), and a positive lower bound \(c\)
for \(Q\) on \(E\le B\). On the nonempty set where \(E^mQ<c\), choose
\(x\) with energy within \(\varepsilon\) of the infimum of the energies
on that set. Then \(E(x)>B\). If \(E(y)<(1-\varepsilon)E(x)\), the
gap in energy is greater than \(\varepsilon\), so \(E(y)^m Q(y)\ge c\).
Comparison gives \(Q(x)\le\varepsilon Q(y)\). Hence with
\(a=1/E(x)\) and \(t=\varepsilon/Q(x)\), either \(aE(y)\ge1-\varepsilon\)
or \(tQ(y)\ge1\). This proves the claimed lower estimate, and the two
limits follow from \(E(x)>n\) and \(tQ(x)=1/(n+1)\).
