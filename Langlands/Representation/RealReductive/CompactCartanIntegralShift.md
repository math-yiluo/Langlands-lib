# Analytically integral shifts for a compact Cartan

The differentials of continuous characters of the compact Cartan subgroup form the additive subgroup `analyticallyIntegralForms`. The trivial character has differential zero. Pointwise products and inverses give addition and negation of the differentials by the corresponding identities for the complex exponential.

The determinant root character has differential \((\dim_{\mathbb C}\mathfrak g_\alpha)\alpha\) by `isAnalyticallyIntegral_finrank_smul`. The root space has dimension one by `finrank_cartanRootSpace_eq_one`, since a compact Cartan is θ-stable. Thus each root is analytically integral. For a positive system \(\Delta\), finiteness of the root set identifies \(2\rho_\Delta\) with the finite sum of its positive roots. Closure of `analyticallyIntegralForms` under that sum gives analytic integrality of \(2\rho_\Delta\).

Knapp, *Representation Theory of Semisimple Groups* (1986), §XII.7, printed pp. 460–461, uses shifts of singular parameters in the construction of limits of discrete series. If \(\lambda-\rho_\Delta\) is analytically integral, the subgroup law gives analytic integrality of \((\lambda+2\rho_\Delta)-\rho_\Delta\) in the same chamber.
