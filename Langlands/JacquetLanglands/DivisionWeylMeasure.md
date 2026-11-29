# Weyl measure decomposition for division units

A rational division torus is the centralizer of a regular unit in a
finite-dimensional central division algebra. `DivisionWeylTorus.IsRepresentativeSet`
selects one such torus per conjugacy class. The existence proof chooses a
representative from each equivalence class.

Suppose the base is a characteristic-zero nonarchimedean local field and the
algebra has its module topology. Use the Borel structures on the unit group
and the tori. For Haar measures on the ambient group and on each representative
torus, `DivisionWeylTorus.exists_compatible` chooses compatible quotient measures.
The ambient measure is right invariant by compactness modulo the center, and
the torus Haar measures are right invariant by commutativity.

For one torus, applying the countable-branch pushforward theorem to its local
Haar identities multiplies the ambient Haar restriction to its image by its
finite rational Weyl order. The images are open and disjoint for distinct
representatives. They cover the regular locus because the torus of a regular
point is its centralizer. Second countability gives a countable decomposition.
The ambient Haar restriction to the regular locus is therefore the sum of the
weighted orbit pushforwards divided by their respective rational Weyl orders.

## Source

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), A.3, printed pp. 55–56, gives the ordinary Weyl integration
formula. The measure decomposition proves the division-unit case on the
regular locus using the local Haar identities and the Weyl fiber count.
