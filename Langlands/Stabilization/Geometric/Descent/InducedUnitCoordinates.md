# S-unit coordinates of bounded points in a product of induced tori

The finiteness argument for the semisimple classes of Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–75, (6.2), uses finite generation of central units. This module supplies the arithmetic argument for the product-of-fields model in `InducedClassNumberProof`.

For a finite family of number fields $E_i/F$, the model has rational points $(\prod_i E_i)^\times$. At a finite place $v$ of $F$, `completedCoordinate` uses the local chart, the projection to the $i$th tensor factor, and the canonical algebra map to the completion at a place $w$ above $v$. Continuity follows from the module topology and the continuity of the chart.

`valuation_on_compact` considers a continuous multiplicative map from a compact group to a completed field. Its values are nonzero. Their valuations are locally constant and have finite image. A maximum is positive and multiplication by the valuation of any group element cannot increase it. The valuation is therefore at most one. Applying this to the inverse gives equality.

`aboveSet` collects the finitely many primes in the extension above the finite places in $S$. For a rational point bounded outside $S$, at each other finite place restrict the completed coordinate to a compact subgroup containing the local point. By the valuation lemma and the compatibility of the chart with rational points, each field coordinate has valuation one off `aboveSet`. This proves `rationalPoint_mem_sUnits`.

Finally `fg_of_bounded` takes an abelian group embedded in the rational points of the model with image bounded outside $S$ pointwise. Its coordinates give an injective integer linear map in additive notation to the finite product of the S-unit groups. `Global.Arithmetic.SUnitIndex` gives finite generation of each factor, and the Noetherian property of the integers gives finite generation of the domain.
