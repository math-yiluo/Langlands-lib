# Fixed tests away from the variable places

`OutsideSquaresStatement` is a variant of [the square comparison](TransferSquares.md) for unitarity. The product decomposition and shift come from Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.9)–(7.4.14), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.4)–(8.4.9). The argument using only nonvanishing at the origin is a deduction here. It does not assert the integral multiplicity conclusion of the global comparison.

Write $S$ for the global component subgroup, $a$ for the Arthur element, $m$ for the orbit count and $\epsilon$ for the pair-factor character on $S$. For identity squares $f$ at the distinguished place and $t$ at the variable auxiliary places, `OutsideSquares` requires unshifted local transfer products $T(z)$, with a common positive scalar allowed to depend on $(f,t)$, such that

$$
  0\leq \frac{m}{|S|}\sum_{y\in S}\epsilon(y)O(y)T(a+y).
$$

The function $O$ is fixed for all these tests. It represents the contribution of the remaining places after shifting. Thus `withOutside O T` at the unshifted component $z$ uses $O(a+z)T(z)$. Only $O(0)\ne0$ is needed. In particular the statement leaves $O(y)$ for $y\ne0$ unrestricted.

Assume positive degree, the Haar hypotheses, `Rows` at the auxiliary places and both point character relations at the distinguished and auxiliary keys. Then the square comparison gives `OccurrenceForms` for the original packet and positivity of $O(0)$ if the packet is nonempty. It also gives `SquareExtracted` on the canonical `transferFactors` slice with scale one. The first implication in the statement records independently that unitarity of the occurrence labels suffices for this last assertion. The slice uses the given localization without the outside multipliers. All assertions leave open the analytic comparison producing the indicated products.
