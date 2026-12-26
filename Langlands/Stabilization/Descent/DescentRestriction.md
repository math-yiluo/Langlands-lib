# Restriction and the comparison with fixed classes on the covering torus

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed p. 839 (the diagram and third condition on $P(H)$) and
pp. 842–843 (comparison at inertia in the proof of (4)). The total boundary
uses p. 838 and the differential on p. 839 as in `DescentInertia`.

For one inertia group $I$ and map $f:I\to W$, `InertiaDiagram` compares
the covering torus $A$ with the full torus $T$ of `DescentChart` by $k:A\to T$.
Write $D(a)=a\tau(a)^{-1}$ on $A$. The map to $T$ respects both actions,
projects onto the adjoint quotient and sends $\ker D$ into $\ker q$. Inertia
acts trivially on $\ker p$, the central subgroup of $T$. The matrices of the
normalizer section have compatible twist-fixed lifts in the covering group.

`FixedClasses` represents $(A/D(A))^I$ by taking those $a$ for which
$\rho_w(a)a^{-1}\in D(A)$ for every $w$, then quotienting by differences.
`LocalClasses` is the ambient group of local cochain pairs modulo the restricted
total boundaries. `DescentRestrictionStatement` constructs homomorphisms
$\mathrm{res}$ from the parameter group and $\phi$ from `FixedClasses` to this
common group. The latter sends $[a]$ to the class of
$(q\circ k\circ v,p(k(a)))$ for any choices
$D(v(w))=\rho_w(a)a^{-1}$. The test $\mathrm{res}([t,s])\in\mathrm{im}(\phi)$
is equivalent to existence of such $a,v$ with both projected coordinates
**equal** to the restricted coordinates. It implies `InertiaLift` at each
inertia element.

The assertion is algebraic at inertia. It compares images modulo the same
boundaries as in the diagram, without identifying all ambient cochains with
continuous hypercohomology. It requires no continuous choice of lifts $v(w)$.
The comparison maps, the inclusion of the fixed torus and connectedness in
`InertiaCover` are inputs. The theorem does not construct the covering group
or assert unramifiedness of the auxiliary torus.
