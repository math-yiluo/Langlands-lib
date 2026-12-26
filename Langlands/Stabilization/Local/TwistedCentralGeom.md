# The central integral on upper geometric distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, p. 196, extends point integrals by linearity.
II.1.10, pp. 215–216, compares the height cutoff with the central
integral and treats independence of the lifted distribution.
`TwistedCentralGeomStatement` gives the linear extension and the
character relations for the ordinary compact term of vol. 2,
VIII.1.9, pp. 954–955, in the auxiliary setting of VIII.2.2 and
VIII.2.5, pp. 957–958 and 960–961.

Use the upper groups, character \(\chi\), compact maps and Haar
measures of [central averaging](TwistedCentral.md). Assume the
[ordinary generation and relation hypotheses](TwistedGeometric.md)
on the measured generators \(\gamma_p\) of the upper Levi. At each
level \(g\) there is a unique linear map \(I_g\) from the upper
geometric distributions to linear forms on auxiliary character tests
such that
\[
 I_g(\gamma_p,u)=A_g(u,p),
\]
where \(A_g\) is [the integral over the center](TwistedCentralSlice.md).
Thus the average respects all linear relations among the measured
generators. It also kills the span `CentralTower.relations` of
\(\gamma_{i(z)p}-\chi(z)^{-1}\gamma_p\). This gives independence
under changes by these relations. Identification of this quotient
with the space of distributions for a prescribed central character
requires the corresponding geometric projection theorem.

For fixed \(u\), one compact set in the projected bottom group controls
all the values. If a finite union \(O\) of upper orbits carries \(d\)
and its projection misses the twisted conjugates of this compact set,
then \(I_g(d,u)=0\).

Finally let \(d=\sum_p c_p\gamma_p\) and take a finite height
multiplier \(b\) equal to one at the image heights of the points with
\(c_p\ne0\). For any compact test \(v(x)=b(H_g(x))u(x)\),
\[
 I_g(d,u)={}^c I_M^g(d,[v]).
\]
This uses the heights of the given presentation and allows arbitrary
values of the multiplier elsewhere.
