# Orbit sums and the norm character

The diagram comparison for Mœglin–Waldspurger I.6.3(13) uses both
absolute lattice labels and norm coordinates. Here the twist preserves
the base. For each indivisible restriction $r$, `orbitAt` chooses
a lift, uses the existence of the norm character from
`DiagramAmbientRegularProof` and supplies the period equation proved in
`DiagramDoubleFibre`. `norm_eq_of_over` shows that the resulting
character agrees with the norm attached to any lift of $r$ or $2r$.
The two-to-one period relation compensates for doubling the restriction.

`rootNorm` and `corootNorm` sum the roots and coroots over the lifts
of $r$ itself, inside the respective lattices. `rootNorm_fixed` proves
invariance of the root sum by reindexing the fibre with the twist.
On fixed cocharacters the sum evaluates as the restriction multiplied
by the cardinality of the fibre. This is the period and hence gives the
value of the norm character there. Apply this identity to the full norm
of any cocharacter. Invariance on the left and the quotient map on the
right introduce the same positive integer, which cancels to give
`rootNorm_apply` on the entire ambient lattice.

For `corootNorm_eq`, enumeration of the fibre by one period of the
twist gives the formula directly, since transporting a coroot by the
twist transports its index. `norm_pair` records both identities at
`orbitAt`.
