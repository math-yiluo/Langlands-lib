# Determining the signs of lifts by two-point products

For a reference unitary lift $U$ of a row $X$, `HasTraceProductRestriction X U S c` asks for a function $a$ on the norm-one group satisfying two conditions.

* A global trace density for the negative component of $U$ agrees with $a$ almost everywhere on $S$ in the sense of `HasTraceRestriction`.
* For almost every $g$ in $S$ and then almost every $t$ in $S$, one has $a(g)a(t)=c(g)c(t)$.

The products use no complex conjugation. The quantifiers use the restricted measure successively. The exceptional set for $t$ can depend on $g$.

## Recovering a sign

Suppose $c$ is not almost everywhere zero. `ae_eq_or_neg_of_pair_products` chooses $g,t,r$ where $c$ is nonzero, with the product identities on all three pairs and the identity at $g$ valid against almost every other argument. To see why this is possible, choose $g$ with the latter property, then choose $t$ satisfying the identity with $g$ and having the same property, then $r$ satisfying both identities. Each choice imposes finitely many almost everywhere conditions on the nonzero set. Multiplying the identities at $(g,t)$ and $(g,r)$ and using the one at $(t,r)$ yields

$$a(g)^2 c(t)c(r)=c(g)^2 c(t)c(r).$$

Thus $a(g)=\pm c(g)$. Cancelling $c(g)$ in the identity against almost every other argument gives one common sign. This argument avoids applying an almost everywhere identity on the diagonal.

With `IsConnectedRealPoints` and a compact Cartan, `hasTraceProductRestriction_iff` identifies the product condition with existence of a unique lift having restricted density $c$. For the negative sign twist $U$ by the nontrivial component character. Uniqueness follows from `existsUnique_traceRestriction_iff`. Conversely, the reference lift differs from a realizing lift by a component character, whose square is trivial. Its values therefore cancel in the product.

## Regular elliptic families

In the rotation model, assume a topological isomorphism, a preconnected compact Cartan, a Cartan positive system, real linear independence of the frame forms and a measure positive on nonempty opens. Suppose the chamber weight on the distinguished plane is zero. By `stableWeight_descending_iff` the shifted weight comes from a strictly decreasing positive sequence. Every support label has the prescribed count of positive planes. Hence `regularSlice_not_ae_zero_iff` supplies nonvanishing on the regular locus for every row.

Fix the orthogonal block data, existence of an ordered presentation, the support-sign bijection and a family of component extensions. `existsUnique_realizesRegular_shifted_iff` deduces uniqueness whenever a family of orthogonal lifts realizes the regular values, by `existsUnique_realizesRegular_iff`. The complementary density may vary with the family. `existsUnique_realizesRegular_products_iff` characterizes this existence and uniqueness by the product condition for every row of any one given reference family. The proof uses `realizesRegular_iff` to pass between the transformed values and the individual rows, and transports the resulting lifts through `liftEquiv`.

The product conditions are hypotheses for obtaining a realization. The equivalences alone do not construct the global trace densities or prove their required products.
