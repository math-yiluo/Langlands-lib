# The product of local group signs

For a connected reductive group over a field of characteristic zero, `groupSign` selects the value in $\mathbf Z^\times$ obtained from the central boundary and the half-sum character, using `HasGroupSign` over the standard algebraic closure. It tests whether the corresponding two-torsion Brauer class is zero. The total definition returns $1$ if there is no such value. `GroupSignProductStatement` characterizes the selected value for connected reductive groups, ruling out this fallback there, and asserts invariance under rational isomorphisms. Over general fields this is a zero test. Its use as a local sign is for the completions in the product below.

For a number field $F$, let $G/F$ be connected reductive and let the groups $V_v$ and $W_w$ be isomorphic to $G_{F_v}$ and $G_{F_w}$ over the corresponding finite and infinite completions. Only finitely many finite places have sign different from $1$, and
$$
  \left(\prod_{v\text{ finite}} e(V_v)\right)
  \left(\prod_{w\mid\infty} e(W_w)\right)=1.
$$
The second product includes complex places. This is the number-field case of the product formula in R. Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983), p. 297, with the construction on pp. 291–292. Allowing separate isomorphic models makes the result applicable to local centralizers identified with scalar extensions of a rational centralizer.
