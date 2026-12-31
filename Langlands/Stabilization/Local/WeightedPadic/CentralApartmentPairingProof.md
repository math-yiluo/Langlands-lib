# Evaluating on the split component and summing over the Weyl group

`centralApartmentPairing` proves `CentralApartmentPairingStatement`.

First factor a split component $A$ through the given maximal split torus $T$. By `relativeSplitCentralDirections`, the real cocharacter map from $A$ has image exactly the common root kernel $C$. Character evaluation commutes with this factorization. Restriction to $A$ is injective with finite-index image on rational characters, so `BruhatTits.Cartan.restrictionEvaluation_bijective` gives bijectivity there. Lifting vectors of $C$ to $A$ now proves the first claim.

For $x$ in the full apartment form the sum $s=\sum_{w\in W}wx$ over the finite relative Weyl group. Left multiplication permutes the summands, so $s$ is fixed. For each relative root the corresponding reflection negates that root. Invariance of the pairing then gives zero evaluation on $s$, hence $s\in C$.

Restrictions of rational characters are fixed by $W$. Consequently their evaluations on $s$ are $|W|$ times their evaluations on $x$. The same identity holds for the inner product against any $y\in C$, since $W$ acts isometrically and fixes $y$. The first vanishing test forces $s=0$ by bijectivity on $C$. The second forces $s=0$ by taking $y=s$. Both tests therefore agree, since $|W|$ is positive.
