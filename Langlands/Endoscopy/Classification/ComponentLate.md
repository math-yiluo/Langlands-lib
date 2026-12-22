# The late comparison and unitarity with the component criterion

`ComponentLateStatement` specializes the [two late implications](LateStages.md) to `LocalSystem.componentClaims`. The distinction matters for the split binary orthogonal group. Its identity torus has index two, and even the trivial representation can fail the full-center coefficient test. See [the criterion for local labels](LocalPacketTemperedness.md).

## Tempered inputs

For an irreducible complex representation $\rho$ of a group and a finite-index subgroup $U$, `CharacterQuotient U ρ` asks for a character $\chi$ of $U$ of modulus one and a nonzero linear functional satisfying $f(\rho(t)v)=\chi(t) f(v)$ on $U$. The first conclusion is an invariant positive definite Hermitian form for $\rho$ on the whole group. Neither normality of $U$ nor a decomposition of the restriction is needed.

`L.TemperedTests G ψ` asks for this functional on the identity subgroup of every packet occurrence when that subgroup is abelian of index two. On all other groups it asks for the matrix coefficient test modulo the full center. The second conclusion is both component temperedness and unitarizability of every occurrence. This implication holds at any key where the tests are given. Establishing the modulus of the torus character from the parameter is a separate input.

## Inputs and conclusions at degree $N$

Write `D := L.lateComparisons C` and `A := L.componentClaims D`. The local table, transfers, and representations remain those of `L`. For every index $G$ of standard degree $N$, `L.ComponentLateSources D p N` uses `A.Below G` in each of three hypotheses.

* For tempered parameters it requires `TemperedTests`.
* Given also `A.AllParameters G`, it requires `EarlierInput` on the global range of [LateStages](LateStages.md). This includes the restricted comparison and discrete realization on the same [fibre](LateComparison.md).
* Given `A.AllParameters G`, for each non-tempered parameter outside `DistinctGood` it also requires [residual induction data](ResidualInduction.md) and a $p$-adic field over which the assigned general linear factors satisfy [ProperSpeh](LateSpeh.md). The field may depend on the key, allowing the field for the unitary group factors to be the extension field.

Under these assumptions the third conclusion gives `L.ComponentLateSteps D G` at every such index. With `Below` and `AllParameters` one obtains `A.unitarityInput G`, namely `L.LateInput G`. With those hypotheses and this late input one obtains `A.UnitaryStage G`. These implications use neither the same-degree final comparison nor exhaustion. The input identifications with concrete packets, parabolic models and global spectra remain to be established in any application.

Finally, for a $p$-adic field and its local Weil group, inputs at every degree give the steps at every index. At `oddSO 2`, `mixedPlane` is neither tempered nor co-tempered. `Below` and `AllParameters` there imply unitarity for every occurrence of that parameter under the same hypotheses.

The order and global hypotheses follow the discussion of Arthur, *The Endoscopic Classification of Representations*, Proposition 2.4.3 and §7.4, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §§8.4–8.5, in [LateStages](LateStages.md). For the local conventions and the postponement of positivity see Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.2, 1.6, 1.10 and Example 4.4.1. For the general linear positivity result see Tadić, *Classification of unitary representations in irreducible representations of general linear group (non-archimedean case)*, Appendix, Theorem A.8. The finite-index criterion and the formulation using this table are derived here.
