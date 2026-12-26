# Growth in the smooth compact picture and Jacquet heredity

This module supplies the inner parameter estimate for induction in stages in the archimedean comparison of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. It derives the estimate from the topology of smooth induction and the derivative bounds of `ArchimedeanOrbitWords`.

## Translated sections

`PolynomialSeminormBound s F p` means that for one natural number $m$ and each input $i$ there is a nonnegative constant $C_i$ such that $p(F(i,g,z)) \le s(g)^m C_i$ for all $g$ and $|z|<2$. It is the induction predicate for passing from coordinate estimates to arbitrary continuous seminorms.

For a unitary Hilbert representation `σ` of the zero Levi and any affine parameter line `p`, `ParameterLine.moderateFlatAction` proves `ModerateFlatAction σ p`. The translation of a flat section transported to the fiber over `p 0` is weakly holomorphic on $|z|<2$. For every continuous complex seminorm $r$ there is a degree $m$ for which the seminorm of the translated section is bounded by $C_f\,\mathrm{scale}(g)^m$ throughout that disk and for every $g$. The constant may depend on the flat section $f$.

The map into the product of compact derivative spaces induces the smooth topology. In this product description, `exists_coordinates_dual` from `ArchimedeanSmoothTests` expresses a continuous scalar test as a finite sum of continuous linear forms on individual coordinates. The coordinate holomorphy from `CompactWordEstimate.flatOrbit_word` therefore gives weak holomorphy. `Seminorm.induction_add_of_continuous` propagates the coordinate bounds through zero, sums, domination and nonnegative rescaling. The sum uses the maximum of the two degrees because the algebraic scale is at least one. Indexing the input by the subtype of flat families keeps this degree independent of the input.

## Inner parameter lines

On a real reductive group with the Borel measurable structure, let `c` be a generic outer cell and `a` the inner cell. Assume `σ.IsUnitary`, `SmoothWhittaker a ψ σ ω` and `EntireJacquet a ψ σ ω L`. Then `EntireJacquet.innerLineBounds` proves `InnerLineBounds c χ x L` for every inner exponent `x`. The refined coefficient remains unitary, so the translated section estimate applies along every line of the refined induction. `EntireJacquet.polynomial_of_action` passes it to the inner Jacquet evaluations. `PolynomialInnerEvaluations.bounded` absorbs the power into a translation of the outer exponent. `BoundedInnerEvaluations.bounds` uses `GenericCell.outerDecay` and the continuous unitary character to obtain integrable majorants.

Assume also that the inner measure is s-finite, `CellProduct a c d ψ χ` gives a measure-preserving chart from the product to the full cell `d`, and the refined inducing functional is smooth Whittaker on `d` with an entire full Jacquet family `Ω`. `CellProduct.jacquetStages_of_generic` applies `CellProduct.jacquetStages` with the bounds just proved to give `Nonempty (JacquetStages c χ σ x (L x).val Ω)` at every `x`.
