# One global class for all the local products

`DescentCentralProductStatement` isolates the calculation of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.6, pp. 885–886, especially (2) and the formula for \(\xi\).
It treats the complexes of centres used on p. 883.

For a geometric point write \(\delta y(\sigma)=y\sigma(y)^{-1}\).
Suppose the boundaries of three elements \(Y=c(z)\pi(y)\), \(Y'\)
and \(Y''\) satisfy \(\delta Y\,\delta Y'=\delta Y''\).
Assume that every value of \(\delta y\) commutes with every value of
\(\delta y'\). This is the geometric commutation used here, as when
the lifted boundaries lie in the same torus. The statement gives a
continuous global cycle \(t=(1,\xi,zz'/z'')\) with
\[
 b(\xi(\sigma))=\delta y(\sigma)\delta y'(\sigma)
                     \delta y''(\sigma)^{-1}.
\]

`DescentLocalization` records restriction along a continuous group
homomorphism and compatible maps of the simply connected groups and
centres on geometric points. `cycles` and `onH0` implement localization
by restricting the cochains and mapping the coefficients. The first term
of each complex of centres is trivial.

For every localization, take the three local cycles \(r,r',r''\)
specified by `DescentCover.IsPair`, using the localized global data
and local factors
\[
  (w,ik),\quad (w',i'k'),\quad (ww',ii'k'k).
\]
These are factors in the centre and the simply connected group.
The compact lifts occur in reverse order in the third pair.
Assume that both compact boundaries are central and that \(i\)
commutes with each value of \(\delta i'\), as follows in the source
from centrality in \(I_{\star,\mathrm{sc}}\).
Then \(rr'/r''\) is the localization of \(t\), both on cycles and on
degree-zero classes. Thus the same global class accounts for the
discrepancy at every place. The assertion presupposes the local pairs.
It does not construct the integral data or the adelic quotient.
