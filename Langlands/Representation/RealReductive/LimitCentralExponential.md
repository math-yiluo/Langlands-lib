# Central exponentials on limits of discrete series

`HasCartanCentralAction` prescribes the action of each central element of the form $\exp X$ for $X$ in the given Cartan. For every positive system $\Gamma$, the scalar is
\[
  \exp\big((\lambda-\rho(\Gamma))(X)\big).
\]
For a connected group, `IsLimitOfDiscreteSeries.hasCartanCentralAction` proves this from the tensoring definition of a limit. `HasLimitSumAt.hasCartanCentralAction` extends the result to an orthogonal Hilbert sum at a fixed Cartan and parameter, allowing different chambers on the summands.

## Argument

The change of positive half sum is a sum of roots by `rhoFunctional_sub_eq_sum_sdiff`. At a central exponential each of these roots has exponential one, as in `CompactCartanWeylCharacterCentreProof`. Hence the formula is independent of the chosen positive system.

Use `isLimitOfDiscreteSeries_iff_downwardTranslation` to write the Harish-Chandra module as the translation of a discrete series at $\lambda+\mu$ by a finite factor of bottom weight $-\mu$. Dominance of both parameters and regularity of their sum identify the positive system of the sum with the chamber of translation. The discrete series scalar follows from `discreteSeriesParameterCentreAction`. On a bottom vector the finite factor acts by $\exp(-\mu(X))$ by `compactAction_exp_of_eigen`. Since the exponential is central, the closed eigenspace is invariant, and irreducibility gives the same formula on the entire finite factor.

`GKModule.HasCompactScalar.translation` multiplies the two scalars on tensors and restricts to the generalized eigenspace. The shifts cancel. The module equivalence transfers this action to the limit and density extends it to the Hilbert space. Finally the equivariant inclusions of the orthogonal sum and surjectivity of their sum give the formula for every vector of that sum.
