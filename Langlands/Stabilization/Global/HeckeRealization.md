# Radius forms and spherical expansions of a realized discrete spectrum

`HeckeRealizationStatement` constructs two descriptions of the spectral side used in Arthur, *The Endoscopic Classification of Representations*, §3.1 (3.1.1), pp. 122–126, §3.2 (3.2.3), pp. 134–136, and §3.3 (3.3.2)–(3.3.3), pp. 138–140. One is a sum of selected operator traces at fixed imaginary norm. The other is an expansion by compatible Satake families outside a finite set of places. Their identification is a derived step towards twisted stabilization. The passage from a height coefficient to an unshifted trace uses the special case of the comparison in `HeckeOrigin` motivated by Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206.

## Hypotheses

Fix a Hecke stage $X$ and a chart `X.TestChart T K`. The central subgroup for the Hecke tests is trivial. The two twists, the infinite compacts and the outside levels agree, and the twist preserves the infinite compact and acts continuously on the finite factor. Let $e$ take each test to an adelic test with the same underlying function. Assume separately that the twist acts by inversion on the canonical central subgroup.

Fix a discrete model $M$ and a reference label $r$. Assume `M.Realizes K S N d` for the spectrum $S$, norms $N$ and coefficients $d$. This includes semi-finiteness, traceability of the selected operators at zero and equality of the partial traces with the corresponding model values there. For **every** finite $V$ containing the base $X.V$, supply a `HeckeOrigin.Display` covering the nonzero parts and realizing the outside characters by compatible families. This entails that the base contains the ramification set of $S$.

`HeckeRealization.Bounds` requires absolute trace estimates at each such display for each level test, separately for the main term and for each proper term. Each scalar trace must be integrable in the height variable, with integrals of absolute values summable over the displayed labels.

The proposition assumes the displayed expansion, bi-invariant summation, shell support, convolution and test type results in `HeckeRealization.Laws`, together with the unit and level sum, regrouping, origin and fixed-radius statements.

## Conclusions and constructions

There are linear forms $I_t$ for all real $t$ with values `HeckeRegroup.piece S N d t (e f)` and expansions $R_t$ satisfying `ExpandsAt X.V`. For each such $V$ and $t$ there is a displayed expansion $Q$ satisfying `HeckeDisplayed.AtShell`. Write $p$ for `family`, the map from displayed pairs at radius $t$ to compatible families. Then
$$
 R_t(V,f)(c)=\sum_{a\in\operatorname{supp}Q(f),\ p(a)=c} Q(f)(a).
$$
The helper `expands` constructs this pushforward using `Finsupp.mapDomain`. The lemma `total` preserves the total sum and `eigen` pulls the common multiplier out of each fibre. The image of a uniform support bound still bounds the regrouped supports, even if entries cancel. No transition law between levels is assumed in this construction.

The same $I_t$ satisfies `HeckeLevi.AtRadius` for each supplied display, and hence `HeckeOrigin.AtLevels` on a cofinal set of levels for nonnegative radii. The helper `value` uses the origin comparison and realization to identify each joint coefficient with the corresponding entry of $Q$. In `at_radius` the two component estimates give a bound for the combined traces. The fixed-radius result and the total of $Q$ give the same unordered sum, proving equality of the two values. Convolution on the displayed pairs transfers to the joint coefficients, and the families with nonzero coefficients lie in the image of the finite support. This works for arbitrary level tests, without imposing the outside unit condition.
