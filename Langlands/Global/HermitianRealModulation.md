# Real modulations of a fiber series

The coefficient estimate in Weil's comparison (*Sur la formule de Siegel dans la théorie des groupes classiques*, 1965, pp. 73–74) uses a compact group of parameters. This variant obtains the same bound from all real modulations of a countable family of distinct real levels. It allows rational levels embedded in the real scalar extension.

For a family of characters $\chi_i$ of an additive group $A$, `modulationGroup` is the closure in the product of circles of the simultaneous values $(\chi_i(a))_i$. This is a compact group. The coordinate characters remain distinct by evaluation on the original image. Absolute summability of the coefficients gives continuity of the series on the whole product by uniform convergence. Hence any uniform bound on $A$ persists on `modulationGroup`. Integrating against the coordinate characters for normalized Haar measure gives `norm_coeff_le_of_modulation`.

`realModulation x` evaluates $\exp(\mathrm i\lambda(x))$ on the algebraic real dual. If $x\ne y$, a functional nonzero at $x-y$ can be rescaled to take value $\pi$ there. This separates the characters, giving `norm_coeff_le_of_realModulation` without any discreteness assumption on the set of real levels.
