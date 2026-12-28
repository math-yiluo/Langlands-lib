# Unimodularity and the half character from a full Jacquet cell

In the nonarchimedean rank-one calculations for AGIKMS v3, Theorem 1.8.1, §§2.1–2.3 and §2.7, the same root coordinates can describe a Jacquet integral and the full radical of the inducing parabolic. This module extracts the geometric data of `RootTorus` in that setting.

`RadicalMeasure.ofDomain` uses equality of subgroups to transfer the Jacquet Haar measure and its parametrization. The closed subgroup is locally compact and second countable. Regularity of the measure follows by metrizability in the sense of a compatible pseudometric and sigma compactness.

`RadicalMeasure.unimodular` compares the Haar integral of a nonzero test with its integral after inverse inner conjugation. The nonzero value ensures integrability after the coordinate change. Invariance in the given parameters then forces the inner modulus to equal one.

For `SplitCell.torus` commutativity makes the parameter change the identity. For `UnitaryCell.torus` the group law gives the map

$$
(x,y)\longmapsto (x,y+\operatorname{skew}(x,b)-\operatorname{skew}(b,x))
$$

for conjugation by the inverse of the element with first coordinate $b$. Integrating in $y$ first makes invariance a consequence of additive Haar translation on the trace-zero line. The two torus lemmas then use the corresponding diagonal Jacobian calculation in `RootModulus`. They require the full-domain equality and membership of the diagonal in the Levi. The unitary proof also uses s-finiteness of the two coordinate measures.
