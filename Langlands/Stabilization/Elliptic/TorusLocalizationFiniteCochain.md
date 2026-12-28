# Comparing the two finite-place cochains

`finiteFormula_tateNakayama` identifies the projection formula of `finite_single` after applying `pointEquiv` with the cochain in `Rigid.IsTorusClassMap.tateNakayama`. The equality holds for each local Galois element $\sigma$.

Use `rowProduct_cocharacterEval` with the equivalence from `quotRes_bijective`. For a quotient element $a$, its image is the restriction of `Quotient.out a`. Thus the unit in the corresponding factor is precisely the value of `kalethaCocycle` on the images of $\sigma$ and $a$. For the cocharacter, multiplicativity of restriction, `finite_restrict` and `chart_extension_galois` identify the local coordinates of the translated global cocharacter with the translate of the local cocharacter by $\sigma\,\mathrm{out}(a)$. This proves equality of the products with the specified order of the Galois actions.
