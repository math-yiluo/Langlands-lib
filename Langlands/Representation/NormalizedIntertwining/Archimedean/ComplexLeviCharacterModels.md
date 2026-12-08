# Complex singleton character models for Levi descent

`complexLeviFineBlocks` places the determinant character of each complex principal-series entry at its matrix coordinate. On `GL₁(ℂ)`, the upper unipotent subgroup is trivial and the principal-series covariance determines a function from its value at the identity. The resulting principal series is the span of the determinant character, so the singleton block has the specified one-character Langlands parameter.

Moving the coarse blocks preserves the character at each corresponding position inside a block. For the convergence bounds, smooth character growth bounds control the norm of the determinant character at each singleton Levi entry. `complexLeviFineBlocks_hasLeviQuotientMajorants` applies the Levi supremum estimate and the archimedean intertwining majorant integrability theorem to these bounds. It gives a right convergence cone for each finite derivative order.
