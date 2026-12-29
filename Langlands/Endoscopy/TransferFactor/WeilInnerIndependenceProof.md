# Independence of the relative value for an inner form

`Weil.innerFormRelativeFactorIndependenceCharZero` proves
`Weil.InnerFormRelativeFactorIndependenceCharZeroStatement` in
[WeilInnerFormCharZero](WeilInnerFormCharZero.md). This is the relative
comparison in Langlands and Shelstad, *On the definition of transfer
factors* (1987), §3.7, Theorem 3.7.A, pp. 28–29, with the cochain and
quotient conventions of §3.4, pp. 25–26.

Fix the Weil transfer data over a nonarchimedean local field of
characteristic zero and two matching pairs with strongly regular points
of the inner form. The theorem compares two witnessed values for the same
point isomorphism $\psi$. The witnesses can use different cochains $u,u'$
realizing $\psi$ and different presentations of the relative torus. The
proof uses the point isomorphism and the cochain identities directly.
It does not need the separate hypothesis `IsBaseChangePointIso` or assert
existence of either witness.

Write $Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$ and let $R$ be the
relative $\Delta_{III_1}$. The two witnesses express their values as
$Q(c)R_U/Q(c')$ and $Q(b)R_V/Q(b')$, respectively.
`Weil.Inner.independence` opens the witnesses and combines three comparisons.

1. [WeilInnerTransport](WeilInnerTransport.md) applies
   `Weil.deltaZeroIndependence` at the first rational image on each side.
   If the conjugators change from $h$ to $d$, put $k=dh^{-1}$ and let $w$
   be the pairing of $\sigma\mapsto k\sigma(k)^{-1}$ with the new dual
   element on the simply connected torus. The ordinary $\Delta_{III_1}$
   uses the inverse pairing, so $Q(b)=Q(c)w$. The second pair gives
   $Q(b')=Q(c')w'$.
2. [WeilInnerQuotient](WeilInnerQuotient.md) descends the two transports
   to $m:U\to V$. The factor $z=u'(\sigma)u(\sigma)^{-1}$ is central and
   contributes $(z^{-1},z)$, which vanishes in $V$. Provided that
   $s_U=m^*s_V$, functoriality of the pairing gives $R_V=R_Uw'w^{-1}$.
3. [WeilInnerDual](WeilInnerDual.md) proves this pullback identity by
   comparing the restrictions to one torus and checking the saturation
   condition on cocharacters using roots of unity.

The units $w,w'$ cancel in the relative product. This calculation requires
no cancellation of a value of $Q$.
