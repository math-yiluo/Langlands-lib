# The ordinary trace and positivity on products of squares

`StableHeckeSquaresStatement` combines three earlier comparisons for a globalization from an assembly of simple lifts. In Arthur, *The Endoscopic Classification of Representations*, §7.4, pp. 418–422, (7.4.7)–(7.4.13), the ordinary discrete expansion and individual stable evaluations precede the use of the local factors. Compare Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, pp. 238–240, (8.4.1)–(8.4.7). The use of the adelic square criterion is a deduction from these comparisons.

`HeckeSetup` fixes the number field of the group as the fixed field for the given involution. At the distinguished and auxiliary places it includes identifications of the local points with the identity subgroups and a measure preserving `IdentityTensor` respecting those identifications. It supplies the cuspidal embedding, ambient parameter and transfer, separation and injectivity hypotheses, stabilization before class selection, and the ordinary Levi, level and discrete spectrum inputs to `LateHeckeFibreStatement`. In particular the conclusions on support and exhaustion in `HeckeRanks.Below` are required only in strictly smaller degree. The inducing sources are required on the fibre of the embedded parameter at each allowed level.

Fix pair factors with their sign laws and `Late.OddPairs`. For a choice of stable class expansions, a test $f$ and unshifted terms $T$, `StableTest` specifies a level representative of $f$ and matching tests, including vanishing on the inactive data in the chosen incidence calculation. It asks for the isolated simple or supplementary comparison on the principal contribution and a lower product expansion with its dictionary for each other datum, as in `LateStableValuesStatement`.

Under `LateHeckeFibreStatement`, `LateStableValuesStatement` and `LateStableEvaluationStatement`, the first conclusion is existence of an `OrdinaryAverage`. This gives one set of expansions and the trace on the corresponding discrete compression. For **every** $f,T$ satisfying `StableTest` for these expansions, the selected form on $f$ equals

\[
 \frac{m}{|S|}\sum_{z\in S}\epsilon(z)\,T(a+z),
\]

where $S$ is the component subgroup, $m$ the orbit count, $a$ the Arthur element and $\epsilon$ the restricted pair-factor character. The series of discrete characters with the given multiplicities has this same sum.

`SquareTests` asks, for every system of expansions as above and every tuple of identity squares, for terms satisfying `StableTest` on its adelic product and `TransferProduct` with a positive scale. The second conclusion is `TransferSquares` for the supplied transfers. It uses positivity of the discrete compression on adelic sums of squares. This step needs no positivity assumption on a local packet. Existence of the field and spectral data, the individual comparison inputs, and the factorizations on matching tests remain hypotheses.
