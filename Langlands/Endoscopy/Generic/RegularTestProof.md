# Normalization of the regular character comparison

`regularTest` proves `RegularTestStatement` for the two weighted character
distributions and the local data in `RegularTest`. For each endoscopic
regular orbit $r$, `SmoothStrong` gives a unique generic index $b$ for
that orbit's Whittaker datum. Its pairing is identically one, so the
hypothesis on identity values gives
\[
 t_b=d_r(b,1)=1.
\]
The choice of $b$ may depend on $r$.

This supplies the endoscopic genericity hypothesis of
`Tempered.regularCoefficient`. Apply that theorem to the two expansions,
the equality on matching tests, the transfer laws, linear independence
and the Whittaker coefficient identities. Writing $P_a$ for the existence
of a nonzero $(U,\chi)$-equivariant linear form on $\pi_a$ and $\gamma$
for `fourierTransferFactor`, we get
\[
 \sum_a (\text{if }P_a\text{ then }c_a\text{ else }0)
   = \gamma\,\Delta(r_0).
\]

The orbit identity replaces $\Delta(r_0)$ by the normalized nilpotent
factor with pairing one, $\Delta_w/\Delta_{\rm opp}$. Apply
`Tempered.weilTransfer` to the decompositions, root rescalings and
splitting identities in `WeilData`. Its cancellation formula with the
two supplied Kottwitz identities gives
$\gamma\,(\Delta_w/\Delta_{\rm opp})=1$. Finally, expanding `indicator`
and distributing multiplication by $c_a$ through the conditional identifies
each summand with $\mathbf 1_{P_a}c_a$. This proves the normalized sum
without assuming uniqueness of a generic index on the original group.
