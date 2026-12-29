# Recovering individual coset traces from full sign sums

Fix a reference unitary lift $U_X$ of each oriented representative. `RowLifts` collects these choices. For an extension label $\rho_X$ in each row, `traceTransform` sums the terms `liftTerm` against the dual element with full sign coordinates $(t,a)$. `traceTransform_extended` expresses this as `extendedTransform` applied to the traces of the labelled lifts on the inverse component.

Let $i(t)$ be `supportComponent` applied to the image of $t$ modulo diagonal signs. Write $p_X(i)$ for the alternating packet pairing and $T_X$ for `orientedTrace` with lift $U_X$. Applying `liftTerm_eq` in each row gives `traceTransform_eq`,

$$
\mathcal T(t,a,f) = \sum_X p_X(i(t)) T_X(a^{-1},f).
$$

For fixed reference lifts, chamber and section, `traceTransform_independent` permits different row extension labels and full sign presentations. At the same coordinates $(t,a)$ the two presentations give the same full centralizer element by `FullSigns.equiv_unique`.

## Detection on all rows

Assume the support signs parametrize the oriented classes bijectively, as in `supportSigns_bijective`. The sums over classes are then finite. At $a=1$ `traceTransform_one` is the integral of the test times `weightedCharacter` with the alternating weights. It uses the ordinary trace formula for each term and integrability from the regular character property.

The map $t\mapsto i(t)$ is onto, by surjectivity of the quotient map and the component equivalence. Thus `alternatingTransform_injective` makes equality with the transform of any array $b$ at all $t$ equivalent to $T_X(a^{-1},f)=b_X$ at every $X$. This is `traceTransform_iff`.

For an array of integrable functions $y\mapsto b_X(y)$ on a measure space, `traceTransform_integral_iff` makes comparison with the integral of the transformed array equivalent to comparison with the integral in every row. The proof commutes a finite sum of integrable functions with the integral and applies the preceding criterion. This criterion does not assert any particular formula for the twisted trace density.
