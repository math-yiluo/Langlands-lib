# Bounding the parameter by a compact highest weight

`discreteCompact` proves `DiscreteCompactStatement`. Fix a positive system $\Delta$ and a candidate compact highest weight $\nu$. Set $X$ equal to the coroot vector of $2\rho_\Delta$ and define the height of $\beta$ to be $\operatorname{Im}(\beta(X))$.

* By symmetry of the root pairing and `isStrictlyDominant_two_rho`, every positive root has positive height. A parameter $\lambda$ defining $\Delta$ has nonnegative height. Indeed, pair $\lambda$ with the sum of all positive roots, using `rootPairingLeft` and symmetry to distribute the pairing. This also handles the empty root system.
* By `discreteSeriesLowestKType`, with the identification of highest weight spaces from `FullSliceRegularSeed`, the form $c=\nu-\rho_\Delta+2\rho_{\Delta_k}$ equals $\lambda+\beta$ for a sum $\beta$ of positive roots. Its height bounds the height of $\beta$ from above. By `finite_boundedRootSums` there are finitely many choices for $\beta$, hence finitely many for $c-\beta$.
* `compactCartanCharacterData` puts the positive systems in the power set of a finite set of roots and guarantees that a regular parameter defines a positive system. Take the union of the bounds over these systems and the prescribed finite set of weights.

For each parameter that occurs, choose one witnessing representation. By `discreteSeriesParametrization`, equivalence is characterized by Weyl conjugacy. Applying the characterization to the identity equivalence gives self-conjugacy of the parameter, so every representation with that parameter is equivalent to the chosen one. The image of the finite parameter set therefore suffices, including when it is empty.
