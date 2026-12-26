# Elliptic lifts modulo a smaller central subgroup

For an `EndoscopicLifts` datum $D$, let $G_*$ be its fixed ambient centre and $M_*$ its fixed Levi centre. A `Refinement` chooses $U\leq G_*$ of finite index. The quotient of $sM_*$ by $U$ projects onto the usual quotient by $G_*$. We keep the inverse image of the elliptic lifts, indexed by the dependent sum `Fine` of the individual fibres. This formulation allows a trace sum over refined parameters to be compared with the coarser expansion in `LiftExpansion`.

For a projection of lift cosets, `Projects.card_preimage` computes each fibre size by adjoining the projection onto the quotient by the entire fixed Levi centre. That quotient has one point. The two-projection fibre formula `LiftCoset.fibre_card` therefore applies to the original fibre. For the refinement it gives exactly $[G_*:U]$, which is finite and nonzero by hypothesis.

Assume the ordinary elliptic lifts form a finite type and $D$ satisfies `Full`. For the induced centre $H_q$ of the lift $q$, the multiplicativity of relative indices gives
$$[H_q:U]=[G_*:U]\,[H_q:G_*].$$
Consequently `expand_eq_sum` identifies the expansion of any complex function $f$ on elliptic lifts with
$$D.\mathrm{leviIndex}\sum_{(q,x)\in\mathrm{Fine}} [H_q:U]^{-1}f(q).$$
The proof splits the sum by $q$, counts the constant summand in each fibre and cancels its multiplicity against the extra factor in the denominator. This calculation is internal to the coset and centre formalism and requires no comparison of orbital integrals.
