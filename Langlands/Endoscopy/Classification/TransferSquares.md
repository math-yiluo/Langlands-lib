# A comparison restricted to products of squares

`TransferSquaresStatement` gives a sufficient positivity criterion for the local argument in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). The restriction to squares and the flexibility in their normalization are deductions using the finite component sum and local character relations.

Take a globalization `Γ` at positive standard degree. Write $S$ for its component subgroup, $a$ for its Arthur element, $m$ for its orbit count and $\epsilon$ for the pair-factor character restricted to $S$. For every tuple of identity squares, including the distinguished test, `TransferSquares` requires local transfer products $T(z)$ for $z\in S$ such that

\[
 0\leq \frac{m}{|S|}\sum_{z\in S}\epsilon(z) T(a+z).
\]

Here the order makes the sum real and nonnegative. The local values use the tests of this tuple. Each $T(z)$ includes a positive real scalar common to the components. It may vary with the tuple. There is no comparison requirement on other tests. `SquareData` also requires regular, right invariant Haar measures at the indicated places, `Rows` for the auxiliary packets and both point character relations at the auxiliary keys.

With both point character relations at the distinguished key, the conclusion gives `SquareExtracted` for the row transfer on the canonical slice with scale one. Thus each Fourier transform is positive on identity squares, and the sum of the Fourier transforms is $m$ times the original normalized unsigned trace on **all** identity tests. This last identity uses the choice of the distinguished function in `transferFactors`. No separate matching decomposition at the Arthur representative is required. `OccurrenceForms` supplies invariant positive forms on the models and their pullbacks to every irreducible representative of each occurrence label.

At an index `G`, `TransferPrior` asks for the indicated data on `GlobalCase`. With `PointCharacter` throughout the index this gives the late input of the row component claims with `squareComparisons`. Unitarity on the complementary parameters then yields `UnitaryStage` and the occurrence forms for every parameter at that index. The criterion leaves the construction of the globalization, the stable evaluation of the average, and the complementary local results as separate inputs.
