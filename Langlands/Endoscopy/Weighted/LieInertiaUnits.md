# Making an inertia column integral

Let $E/F$ have [local-field data](../../LocalField/Extension.md) and let
$I$ be the finite inertia subgroup of $\operatorname{Aut}_F(E)$, defined as
the kernel of the action on the residue field. The additive subgroup
`inertiaUnits` of the coefficient module $E^\times$ is the image of
$\mathcal O_E^\times$. It is stable under the full automorphism group.

For every 2-cocycle $a$ in $E^\times$ and $\sigma\in I$,
`exists_inertiaColumn_unit` proves there exists $u\in E^\times$ such that
\[
   \prod_{t\in I} \frac{a(t,\sigma)}{t(u)}\in\mathcal O_E^\times.
\]
The [column identity](LieInertiaLift.md) then gives the unit property on
every left coset of $I$. This controls the pinned lift when the pinned
action is unramified.

## Proof

By `inertiaColumn_fixed` with zero additive correction, the product of the
numerators is invariant. The assertion thus follows from
`inertia_unit_correction`, which treats any invariant in $E^\times$.
It suffices to treat integral elements, since one may take the inverse.

More generally, for a finite group $H$ acting faithfully on a discrete
valuation ring $R$ with finite residue field and acting trivially on that
residue field, `inertia_associated_norm` shows that every nonzero invariant
is associated in $R$ to a norm. The [valuation formula for the ring of
invariants](../../LocalFactor/Ramification/FixedSubringValuation.md) makes
its valuation in $R$ equal to $|H|$ times its normalized valuation $n$ in
$R^H$. The residue fields are finite, so the required separability holds.
The product of all translates of the $n$th power of a uniformizer of $R$
has this same valuation. The two elements differ by a unit. The proof uses
this argument with $R=\mathcal O_E$ and $H=I$.
