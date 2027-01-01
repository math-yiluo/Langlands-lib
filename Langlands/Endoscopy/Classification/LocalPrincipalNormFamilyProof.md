# Central deformation using rational representatives

`PrincipalCuts.normFamily` proves `NormFamilyStatement` for the saturation
of the rows pushed forward through the two orbit charts. Apply `factorLine`
to the split pairing parameter $A$. It gives one locally constant character
$\chi$ with $\chi(b)=A.\mathrm{value}(b)$, the inverse pairing. For each row
we use the given central maps $z,w$ and base parameter $t$ as witnesses for
`Deforms`. The scalar at $t$ is therefore $\chi(t)$.

For an initial row $R$ in the chambers, `normRows` supplies a regular target
$\delta$ and two transversals. Each list of points is injective since equal
points in chart coordinates give rational points conjugate by the identity.
Choose an entry $y$ of the nonempty target list. It represents the geometric
class of $\delta$. Applying `CentralParameter.OnChambers` with this same
$y$ for each source entry $x$ gives a root line $L_x$ displaying the initial
root product at $1$. This choice works even for an empty source list.
Together with the factor formulas from `normRows` and the individual
adapted orbits from `MeasuredMotion`, these displays give `Row.Adapted`
by the weight-zero restriction in `adaptedNorm`.

Multiply the nonzero polynomial $p$ of `MeasuredMotion` by the polynomial
$q$ from `rootRegular` for the finite family $(L_x)_x$. Since $q(t)\ne0$,
$pq$ is a nonzero polynomial. For $a$ sufficiently close to $1$ with
$(pq)(a)\ne0$, use $p(a)\ne0$ to obtain a translated row $T$ and source
and target bijections $e,f$ from `MeasuredMotion`. Apply `normRows` again
to $T$, obtaining a target $\varepsilon$. Put $b=a/t$. The point equalities
in `Descent.Along` and multiplicativity of the chart inclusion identify
the points of $e(x)$ and $f(y)$ with the left translates by the embedded
$z(b)$ and $w(b)$. In particular $f(y)$ represents the geometric class
of $\varepsilon$ required by `OnChambers`.

Now $q(a)\ne0$ makes $b$ regular for every $L_x$. The same `OnChambers`
witnesses give displays at $b$ and the adjoint pairing comparison
`CentralParameter.Restricts` for the cycle ordered **new, old**.
Surjectivity of $e$ gives displays for the entire new row, so `adaptedNorm`
applies to $T$ as well. For each $x$, the two displays and the cycle
comparison give `CentralParameter.Compares`. The law from `factorLine`
applied to the two normalized factor formulas yields
$$
T.\mathrm{factor}(e(x))=\chi(a/t)\,R.\mathrm{factor}(x).
$$
Combining this equality with the measured comparisons on both lists
gives `Row.Along` and completes `Row.CentralFamily`. The argument allows
$1$ itself to be an exceptional value of $a$.
