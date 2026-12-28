# Evaluating the relative inner factor on exponential diagrams

`RelativeInnerFactorStatement` compares the relative invariant in Langlands–Shelstad §3.4 with the discriminant-free Lie algebra factor used for the ordinary transfer in AGIKMS Appendix D.3–D.4. It assumes `LieKernel.RelativeValueUniqueStatement`, independence of the relative Lie value for two fixed pairs under changes of diagrams and of auxiliary data.

Work over a characteristic-zero nonarchimedean local field with an algebraic closure. Fix connected reductive groups $G,S,H$ and an ordinary context $C$ with inner twist $G\to S$. Assume [`C.CarriesRoots`](../LieKernel/OrdinaryRoots.md) so the uniqueness hypothesis applies to $C$. Take two Lie diagrams $d,d'$ and group points on both sides equipped with `ChartRows.FactorPoints` for these diagrams. Suppose the Lie relative value for the two diagrams is $v$.

Then there are splitting choices $c,c'$ for the diagrams satisfying `ChartRows.InnerComparison`. More precisely, there is a common invariant quotient $U$ with its two maps for which the group pairing defining $\Delta_{III_1}$ has a value. With the two torus points and the two dual elements specified by these data, the choice function `deltaIIIOneRel` gives
$$
v=\frac{\Delta_I(c)}{\Delta_I(c')}\,\Delta_{III_1}.
$$
The existence assertion excludes the default branch of that function. The comparison leaves $\Delta_{II},\Delta_{III_2},\Delta_{IV}$ for the quasi-split part of the group factor.
