# The exceptional residual at one occurrence

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.5–6, pp. 792–794, use the localization sums of VII.1.12,
pp. 772–774, first to reduce VI.5.4 to exceptional classes and then
to recover the parameter identity VII.1.10(i). The intervening
orbital independence argument is X.8.5(1), p. 1247.

`DescentResidualStatement` treats one index $j$ in a geometric
coefficient system, so comparison for the other indices at the same
dimension is unnecessary. `DescentResidual.Reduction` requires the
centre compatibility at $j$, the rational and endoscopic localization
conditions for the sums, and the parameter comparison away from the
exceptional locus for a host outside the quasi-split inner case.
The latter case uses the principal datum convention.

Write $D(X)=A^{\mathcal E}(V,X)-A(V,X)$ for the parameter difference
at $j$, and $d(O)$ for the analogous difference on a stable class.
All values use the given invariant test quotient and the measures
of the system. The remaining local set `classes P j` is
$\chi_V^{-1}(\mathrm{Stab}_{\rm excep,V})$. It is finite and $d$
vanishes outside it. More precisely,

$$
d(O)\ne 0 \iff
\exists X\in\mathrm{Stab}_{\rm excep},\
\operatorname{loc}(X)=\chi_V(O),\quad D(X)\ne0.
$$

Each exceptional $X$ determines a unique local class with singleton
parameter fibre $\{X\}$. Both coefficients agree separately with
their evaluations at $X$. Consequently vanishing on the remaining
local set is equivalent to the parameter comparison everywhere.
Localization alone does not establish that vanishing. The statement
allows empty fibres and requires realization only for exceptional
parameters as specified by `CentreCompatibility`.
