# From ambient Weyl lifts to Levi Weyl lifts

The comparison along a diagram uses the map on split centers in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.7(1), pp. 10–11 and II.4.4–8, pp. 303–309. The results here are
internal consequences of the placed center intersection formula
`PlacedDual.center_inf_fixed` and the integral weight test in
`LeviWeightStabilizer`. They explain why a lift of the star action up to the
**ambient** Weyl group suffices for the comparison.

## Centers in one dual torus

`DiagramTorusMaps.LeviPlacement` uses two dual groups $L,N$ placed in the
same coordinates. The embedding of $N$ factors through $L$, and their
actions agree on points of the center of $L$ in the torus of $N$. Write
$F_L,F_N$ for the images of their fixed centers and $C_L$ for the image
of the full center of $L$. For the based twist of the diagram, write $H$
for the full twist-fixed torus subgroup. The remaining identifications are

* the torus of $N$ is $H^\circ$,
* $F_L\cap H$ is the source Levi center $Z$ for the given action and roots,
* $F_N$ is the image by dual projection of the target Levi center for its
  action and roots.

By `PlacedDual.center_inf_fixed`,
$$C_L\cap F_N=F_L\cap H^\circ.$$
Monotonicity of the identity component gives $Z^\circ\subset F_N$
(`neutral_le`). Also $Z\subset C_L$ and the displayed intersection lies in
$Z$, so $Z\cap F_N=C_L\cap F_N$. Thus the relative indices in $F_N$ agree
(`index_eq`). Under an injective realization of the two parameter subgroups
as $C_L,F_N$, the Levi ellipticity index of the parameters gives
`LeviElliptic` (`elliptic_of_map`).

## The correction

For a source invariant cut, `InvariantCut.mem_leviWeyl_of_neutral` tests
membership in the Levi Weyl subgroup by pointwise fixation of $Z^\circ$
inside the ambient Weyl group. For each invariant Levi weight $x$, its
exponential point lies in $Z$. Raising it to the finite positive index of
$Z^\circ$ in $Z$ puts it in $Z^\circ$. Apply `expWeight_pow_mem_iff` to the
stabilizer of this point with empty root set. The stabilizer fixes $x$, so
`mem_leviWeyl_of_fixed` gives the conclusion.

`DiagramCoverTori.StarLifts.of_placement` starts with a lift $w\sigma(u)$
of each target star operator through the cocharacter quotient. The action
on dual characters is by precomposition. Applying the quotient identity
to inverse cocharacter maps shows that $w\sigma(u)$ fixes every point of
$F_N$. Thus it fixes $Z^\circ$, and $\sigma(u)$ fixes this group pointwise
already. The preceding test puts $w$ in the Levi Weyl group. This step
uses neither ellipticity nor finiteness of the image of the source action.
Construction of ambient lifts and verification of the placement remain
hypotheses.
