# Counting normalized exponents on lower faces

`CentralLowerModesStatement` is an internal reduction of canonical discrete trace class. Fix a number field, a group with induction data $D$, a maximal split torus and a generic cocharacter. Write $\Delta$ for the resulting simple relative roots. A lower face is a standard index $Q$ with $|Q|+2\le |\Delta|$.

For a finite level $U$ and the chosen frame $X$, `IsCentralFaceTerm` describes functions $\psi$ obtained as follows. Take a vector in the discrete eigenblock with real elliptic eigenvalue $s$ and a smooth rational representative as in `RepresentsEigenrow`. Require its evaluation to be a simultaneous eigenfunction for the archimedean center, and all its constant terms at indices with strictly fewer roots than $Q$ to vanish. Take $\psi$ to be its constant term at $Q$. This allows the zero function. The vanishing includes indices incomparable with $Q$.

`HasCentralFaceExponents` requires constants $C\ge 0$ and $k\in\mathbb N$ for which each $R\ge 1$ admits one list of at most $C R^k$ complex-valued real linear forms on relative coroot coordinates. Every such $\psi$ with $|s|\le R$ must have a finite decomposition into `HasExponent` components. For each nonzero component with parameter $\lambda$, the list contains the form
$$
  t\longmapsto \langle \lambda,\operatorname{corootHeight}_{Q}(t)\rangle.
$$
The parameter uses the normalized split action. There is no $\rho_Q$ shift in this list. The hypothesis bounds the number of different forms, leaving their sizes and the degrees of the polynomial factors unrestricted.

Assume `IsCorootCountingFrame`, `IsMaximalFaceCompact`, the eigenrow bound `HasMaximalSectorCount` for the sector with all lower constant terms zero, and `InducingRadialStatement`. Suppose canonical discrete trace class holds for the Levi of each lower face and `HasCentralFaceExponents` holds there at each compact open $U$ with `finiteLevel U ≤ D.K`. Then `CanonicalDiscreteTraceClass` holds for the original group.

This formulation comes from the filtration of `LowerFaceTrace` and the center bound of `ConstantTermCenterBound`. Keeping the joint central eigenvalue during elimination allows the split orbit dimension bound to control polynomial degrees separately from the count of different forms.
