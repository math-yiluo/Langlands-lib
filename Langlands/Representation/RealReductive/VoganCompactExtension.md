# Coinduction from the compact identity component

For a maximal compact group $K$, `isOpen_compactComponent` applies openness of the identity component to the reductive group structure on $K$ from `VoganCompactModel`. The homomorphism `modelCompact` identifies an element of $K^0$ with the same element in the maximal compact subgroup of its compact model. This homomorphism is continuous by the subtype topology.

The auxiliary results in `CompactExtension` concern Mathlib's coinduction of a representation $\theta$ of a subgroup $H$ of a group $J$. Its vectors are functions $f$ with $f(hk)=\theta(h)f(k)$.

* For finite index and finite-dimensional input, evaluation at inverses of representatives of $J/H$ embeds the coinduced space into a finite product of copies of the input space.
* In finite dimension, linear functionals obtained by composing a point evaluation with a linear functional on the input span the dual. The proof uses the vanishing of their common annihilator and gives an induction principle for linear properties of functionals.
* When $H$ is open and the input coefficients are continuous, every scalar evaluation of $f$ is continuous by restriction to the open charts $h\mapsto hk$. Applying dual induction to right translates proves coefficient continuity for the coinduced representation when its space is finite-dimensional.

These are internal tools for extending compact model representations to disconnected maximal compact groups.
