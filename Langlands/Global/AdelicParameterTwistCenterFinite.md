# Center finiteness of twists on a parabolic quotient

`Langlands.Global.parameterTwistCenterFinite` proves
`Langlands.Global.ParameterTwistCenterFiniteStatement.{u}` for an arbitrary universe `u`.
For a standard parabolic \(P_I\) and a maximal compact subgroup \(K\) with
\(P_I(\mathbb A)K=G(\mathbb A)\), the Iwasawa height twist
\(\varphi_\lambda(g)=\varphi(g)m_P(g)^\lambda\) of a smooth, \(\mathfrak z\)-finite
function on \(U_I(\mathbb A)\backslash G(\mathbb A)\) is \(\mathfrak z\)-finite.
[Statement and action data](AdelicParameterTwistCenterFiniteStatement.md)

## Proof

The Lean proof applies `parameterTwistCenterFiniteReduction` to
`Langlands.Automorphic.GroupSchemeFunctions.parabolicLeviCenterRestriction`, both at
universe `u`. The latter theorem supplies, at the identity translate, the finite
algebra map \(p\colon\mathfrak z\to\mathfrak z_M\) that intertwines the ambient
center action with unnormalized restriction to the archimedean Levi.
[Finite Levi restriction](../Automorphic/GroupSchemeLeviCenterRestrictionProof.md)

The reduction uses the common annihilator of the untwisted slices to obtain an
ideal \(I_M\) of finite codimension in \(\mathfrak z_M\) that kills their
right-translated Levi restrictions. Multiplication by the height character
\(\chi\) of the Levi shifts the action through an algebra endomorphism
\(\theta\) of \(\mathfrak z_M\), with \(w\cdot(\chi f)=\chi(\theta(w)\cdot f)\).
The quotient by \((\theta\circ p)^{-1}(I_M)\) embeds in \(\mathfrak z_M/I_M\),
so the contracted ideal has finite codimension in \(\mathfrak z\).
Right translation lets the reduction evaluate the ambient action at each
point by evaluating it at the identity after translation. The same ideal
therefore annihilates every twisted slice.
[Center-finiteness reduction](AdelicParameterTwistCenterFiniteReduction.md)

## Sources

The theorem gives the \(\mathfrak z\)-finiteness part of the assertion
\(\varphi_\lambda\in\mathcal A_P\) in Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024), §2.2, p. 191.
[Bernstein–Lapid](https://doi.org/10.1090/jams/1020)

The finite transfer to the Levi is the one used, in its normalized convention,
in Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series* (1995),
I.2.17, pp. 37–38. The reduction combines its unnormalized formulation with the
change in the Levi action given by the Leibniz rule for the height character.
[Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905.004)
