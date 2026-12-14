# Realizing the local comparison by a rational change of form

`VirtualWitt.HasFrobeniusFrame` asks for a comparison in the period space that is injective, spans the dual isocrystal and satisfies the one-step Frobenius equation. `exists_virtual_frame` uses such a comparison and `HasLocalComparison` to construct a virtual frame for a rational modification of the form. It assumes the designated Weil duality and the adjoint and commutation identities of the field action.

Write the fixed local comparison unit as $b c(z) z$ using `VirtualChange.representedAtP`, where $b$ is a rational virtual change and $c$ is the involution. Precompose the functionals of the comparison with the local action of $z$. This preserves injectivity and spanning because that action is invertible. Commutation with the original action, Frobenius and virtual endomorphism gives the corresponding frame identities.

The identity `local_operator` moves the second copy of the action of $z$ across the pairing by adjointness. The resulting operator for the form changed by $b$ in the new coordinates is the operator for the original form multiplied by the local comparison unit in the old coordinates. Clearing denominators of each new functional gives the integral lifts required by `IsVirtualFrame`, with the same comparison scalar.
