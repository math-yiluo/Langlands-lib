# The split regular defect on the spherical line of SL₂ over ℚ₃

`SL2Check.ValidationStatement` specializes the invariant subtraction,
compact recursion and principal endoscopic formula to the upper unipotent
coordinates of `SL2Shell` and the tests $c\,1_{\mathrm{SL}_2(\mathbb Z_3)}$
of `SL2Chart`. Write $u$ for a nonzero diagonal entry with $u\ne u^{-1}$.
The orbit coordinate is $y=(u-u^{-1})x$. The function `weightedAt` integrates
over $\mathbb Z_3$ with mass one and measures the Iwasawa interval in
lattice units. This uses the explicit chart and the spherical scalar from
`SL2Spherical`. The statement does not assert a general disintegration of
quotient measure or a construction of induced representations.

For $z=\chi(3)$ the inverse Fourier factor at height
$n=-\operatorname{ord}_3(u)$ is $z^n$. The ordinary correction is the
unit-circle mean of $W(z)z^n$, with $W(z)=4z/((z-3)(3z-1))$. The compact
correction takes the mean at $0<R<1/3$ for $n>0$, at $R^{-1}$ for $n<0$,
and the half sum for $n=0$. The statement asserts that this correction
vanishes at every height. With the resulting zero compact map from the
ambient line to the torus, the two rows `raw` and `compact` satisfy
`CompactSystem.Recursion`.

The split torus has the principal datum with identity stable projection.
In the dual $\mathrm{PGL}_2$ the connected centralizer of a nonidentity
element of the diagonal torus is the torus, split and hence nonelliptic
as a proper endoscopic group here. Accordingly `principalSystem` uses
an empty proper family. The trace parameter is $u+u^{-1}$, with empty
exceptional set. Both integral maps use the same extension of the regular
rows described in `SL2Chart`.

At $u=2$ the asserted ordinary and principal endoscopic values are both
$7c/6$, and the compact value is $2c/3$. At $c=1$ the compact value also
equals `weighted` minus the compact coefficient of Arthur's normalized
spherical trace. On the whole split regular locus the map `Epsilon.epsilon`
is zero in this model and its evaluation equals the endoscopic integral
minus the ordinary one.

The formulas specialize Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, II.1.6 and II.1.12 (vol. 1, pp. 197 and 230), VIII,
Introduction (1) (vol. 2, p. 933), VIII.1.8(5) and VIII.1.9(1) (p. 954),
VIII.3.9 (p. 969) and VIII.4.4. The normalized comparison uses Arthur,
*The invariant trace formula I*, pp. 335, 338 and 340–342. The numerical
values are consequences of the rank-one calculations in these coordinates.
