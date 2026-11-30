# The filtration argument for induction descent

`InductionDescent.filtration P depth k` is the sum of the generating submodules whose depths are at least `k`. Suppose this filtration starts at the whole space and the depths have a finite upper bound. Suppose each operator `T i` acts by a scalar `a i j` on `P j` modulo the deeper submodule, with `a i i` nonzero. The remaining premise is that the linear span of the operators is closed under composition, which follows from checking the products of generator pairs.

`InductionDescent.exists_identity_expansion` forms the factors `1 - (a i i)⁻¹ T i`. Every factor preserves each generating piece modulo the next deeper subspace. The factor indexed by that piece maps it into the deeper subspace. Consequently an ordered product containing every factor raises the filtration. A power past the upper depth bound is zero. The operator `1` minus this power belongs to the span of the `T i` by the identity `1 - p q = (1 - p) + (1 - q) - (1 - p)(1 - q)`. Expanding by finitely supported coordinates gives the desired expression for the identity. The order of the product is arbitrary and the operators can fail to commute.

This is a linear algebra form of the filtration and operator expansion in Bernstein–Deligne–Kazhdan, §5.5. Their proof uses separate products at each depth. Here each factor has scalar action on each generating piece modulo the next deeper subspace, so a single product raises the depth on every layer.

- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for reductive p-adic groups*, J. Analyse Math. 47 (1986), 180–192. Literature ID `bernstein-deligne-kazhdan-1986-trace-paley-wiener`, SHA-256 `2f422d01982c19c65541cb15297694b573ec517220fe7ecd3c0ec180c8c1e472`, §5.5, printed p. 190.
