# Counting pairs over each base class

For [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §5.3](https://arxiv.org/abs/2410.13504v3), take a finite family of weight strings of lengths $a_i$ with base classes $\rho_i$ fixed by the involution $D$. Suppose every odd string has its base class at the middle position. The number of conjugate-dual pairs in the union with multiplicity is the sum of `fiberPairs` over the distinct bases. At $b$ this summand is

$$
\sum_{\rho_i=b}\lfloor a_i/2\rfloor +
\left\lfloor\#\{i\mid\rho_i=b,\ a_i\text{ odd}\}/2\right\rfloor .
$$

`WeightString.card_lower` counts the positions below their reversals by subtracting the middle from the total. The rest of each string is their image under $D$ together with its middle, which is fixed by reversal. Thus `pairCount_classes` removes the paired positions from the entire family in one step. For a multiset supported on fixed points, `pairCount_fixed` uses a labeling by pairs and distinct leftovers. At each class, half the count rounded down recovers the count of pair labels. Summing over a finite set containing the support gives the number of pairs. Applying this to the middle positions and grouping the other contributions by base proves `pairCount_fibers`.

The calculation permits repetitions and even mixed length parities over one base. If all lengths there are odd, the middle term is half the number of occurrences rounded down. For all even lengths it vanishes.
