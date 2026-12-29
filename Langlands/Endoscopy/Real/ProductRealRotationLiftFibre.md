# Labelling the extensions of an oriented representative

Fix the `FullSigns` parametrization $Y$ of the full parameter centralizer, the marking $z$ and an oriented class $X$. Choose a `UnitaryLift` $U$ of its representative. This choice sets a reference for the labelling.

For a character $\rho$ of the full centralizer extending `extensionLabel Y z X`, write $\nu_\rho$ for the component character of its image under `extensionEquiv Y z X`. Then `Frame.labelledLift` assigns the action

$$
(g,a)\longmapsto \nu_\rho(a) U(g,a).
$$

`UnitaryLift.twist` constructs this action on the original space. It remains unitary since a complex character of $\mathbb Z^\times$ takes values in $\{1,-1\}$. The action is continuous since the component group is discrete. Its restriction equals the original action. `labelledLift_packet` verifies the fixed space matching with the identity intertwiner. By `extensionEquiv_twist` at the identity torus point, $\nu_{\rho\otimes\chi}=\nu_\rho\chi$, so the family satisfies `MatchesUpToEquivalence`.

Under the hypotheses of `Frame.oriented_intertwiner`, `labelledLift_fibre` proves `HasStableExtensionFibre`. Indeed $Y$ identifies the full centralizer with the product of the plane signs and $\mathbb Z^\times$. This gives finiteness, commutativity and surjectivity of the projection onto components. The ordinary constituent is irreducible and unitary, and the marking argument gives its stability. The extensions are irreducible by restriction. These are the inputs to `stableExtensionFibre`.

In particular the labels are in bijection with bounded extensions on the fixed space, and each test admitting an ordinary trace has a unique weighted packet term for each centralizer element. The choice of extension *within* the fixed matching does not affect this weighted term. Changing the reference $U$ can change the matching itself. The construction does not identify a preferred normalization.
