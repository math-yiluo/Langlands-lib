# Changing the distinguished element with fixed extension

This step of the comparison in Langlands and Shelstad (1987), §§1.2 and
4.4, replaces $s_D$ by $z s_D$ for $z$ in the identity component of the
centralizer of the extension. `Weil.LS.transfer_data` reuses the fixed
transfer data since the extension stays the same. By `exists_coordinates`,
each admissible choice has a [family of fixed torus coordinates](WeilLSCoordinates.md)
$t_w$ for the multipliers. `adjust` changes just $s_T$ to $t_zs_T$.

`sc_values` restricts this family to the simply connected preimage torus.
Its component there is trivial by [`neutral`](WeilLSComponent.md). Hence
[`pairing_mul`](WeilLSRelative.md) transports a pairing witness in both
directions, by multiplication or division. The splitting invariant gives
$\Delta_I$ directly (§3.2, p. 22). For the quasi-split $\Delta_{III_1}$,
the pairing at the matching class is the **inverse** of the proposed value
(§3.4, p. 25). Each predicate on proposed values is unchanged.

In `choice` the two $\chi$-embeddings defining $\Delta_{III_2}$ use the
same extension and sections (§3.5, p. 27). Thus their comparison also
gives the same predicate. Applying the same value selection to equal
predicates gives equal factors. All inputs to $\Delta_{II}$ and
$\Delta_{IV}$ stay fixed. This proves admissibility of the adjusted choice
and equality for both $\Delta_0$ and the product omitting $\Delta_{III_1}$.

Finally `inner` adjusts both choices of a relative evaluation, retaining
the twist, cochain and quotient. [`relative_values`](WeilLSRelative.md)
preserves the existence and selected value of the relative pairing. The
two product equalities and this last equality give the original relative
value with the new distinguished element.
