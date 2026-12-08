# The standard Borel half modulus on the adelic diagonal

`kpStandardBorelMatrixHomeomorph` identifies the adelic points of the standard Borel scheme of `GL_r` with the upper triangular adelic matrices. The group map comes from the inclusion of the Borel followed by the group-scheme-to-matrix comparison. Its range is the upper triangular subgroup, and the closed subgroup embedding gives its topology.

The scheme half-modulus height at a diagonal adelic point is the square root of the modular character of its preimage in the Borel. Transport the modular character through the group homeomorphism and use its matrix formula as the product of positive-root norms. Taking the square root yields the half-modulus factor of Kazhdan and Patterson, *Metaplectic Forms*, §II.1, printed pp. 108–109. Pulling back to the rational power-center subgroup gives `kpStandardBorel_heightPower_halfModulus_rationalPowerCenter`.
